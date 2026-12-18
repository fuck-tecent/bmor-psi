import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.EntireFactor
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.RieszMultiplicity

namespace FullMoment
open Dwork
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma disk_series {G : PowerSeries ℂ_[p]}
    (hG : IsPadicEntire p (fun n => PowerSeries.coeff n G)) (r : PosReal) :
    TateDisk.toPowerSeries (hG.toTateDisk r) = G := by
  ext n
  rw [TateDisk.coeff_toPowerSeries, IsPadicEntire.toTateDisk_coeff]

lemma disk_series_D {r : PosReal} (g : TateDisk p r) :
    TateDisk.toPowerSeries (TateDisk.D g) =
      PowerSeries.X * PowerSeries.derivative (TateDisk.toPowerSeries g) := by
  ext n
  rw [TateDisk.coeff_toPowerSeries, TateDisk.coeff_D]
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ,
      TateDisk.coeff_toPowerSeries, mul_comm]

lemma disk_series_entire (G : PowerSeries ℂ_[p])
    (hg : ∀ r : PosReal, ∃ g : TateDisk p r, TateDisk.toPowerSeries g = G) :
    IsPadicEntire p (fun n => PowerSeries.coeff n G) := by
  intro R hR
  obtain ⟨g, h⟩ := hg ⟨R,hR⟩
  refine ⟨‖g‖, norm_nonneg _, fun n => ?_⟩
  dsimp only
  rw [← h, TateDisk.coeff_toPowerSeries]
  exact TateDisk.term_le_norm g n

lemma disk_derivative_diff {G H : PowerSeries ℂ_[p]}
    (hG : IsPadicEntire p (fun n => PowerSeries.coeff n G))
    (hH : IsPadicEntire p (fun n => PowerSeries.coeff n H)) (r : PosReal) :
    TateDisk.toPowerSeries (TateDisk.D (hG.toTateDisk r) * hH.toTateDisk r -
      TateDisk.D (hH.toTateDisk r) * hG.toTateDisk r) =
      PowerSeries.X * PowerSeries.derivative G * H -
        PowerSeries.X * PowerSeries.derivative H * G := by
  rw [map_sub, map_mul, map_mul, disk_series_D, disk_series_D, disk_series, disk_series]

lemma disk_derivative_ratio_rational (s : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (hs : ∀ n, |(s n : ℝ)| ≤ C^n)
    {G H : PowerSeries ℂ_[p]} (h0 : PowerSeries.coeff 0 G = 1)
    (h1 : PowerSeries.coeff 0 H = 1)
    (hG : IsPadicEntire p (fun n => PowerSeries.coeff n G))
    (hH : IsPadicEntire p (fun n => PowerSeries.coeff n H))
    (he : PowerSeries.mk (fun n => (s n : ℂ_[p])) * (G*H) =
      PowerSeries.X * PowerSeries.derivative G * H -
      PowerSeries.X * PowerSeries.derivative H * G) :
    ∃ P Q : Polynomial ℂ_[p], Q.coeff 0 = 1 ∧
      (Q : PowerSeries ℂ_[p]) * PowerSeries.mk (fun n => (s n : ℂ_[p])) = P := by
  let A := PowerSeries.X * PowerSeries.derivative G * H -
    PowerSeries.X * PowerSeries.derivative H * G
  have hA : IsPadicEntire p (fun n => PowerSeries.coeff n A) :=
    disk_series_entire A fun r => ⟨_, disk_derivative_diff hG hH r⟩
  have hB : IsPadicEntire p (fun n => PowerSeries.coeff n (G*H)) :=
    disk_series_entire (G*H) fun r => ⟨hG.toTateDisk r * hH.toTateDisk r,
      by rw [map_mul, disk_series, disk_series]⟩
  have hB0 : PowerSeries.coeff 0 (G*H) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 h1 ⊢
    rw [map_mul, h0, h1, one_mul]
  have mk (g : PowerSeries ℂ_[p]) :
      PowerSeries.mk (fun n => PowerSeries.coeff n g) = g := by
    ext n
    rw [PowerSeries.coeff_mk]
  obtain ⟨P,Q,hQ,heq⟩ := borel_dwork_rational s C hC hs _ _ hA hB hB0
    (by rw [mk, mk]; exact he)
  let φ := Rat.castHom ℂ_[p]
  have hm (T : Polynomial ℚ) :
      PowerSeries.map φ (T : PowerSeries ℚ) = (T.map φ : PowerSeries ℂ_[p]) := by
    ext n
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  refine ⟨P.map φ, Q.map φ, by rw [Polynomial.coeff_map, hQ, map_one], ?_⟩
  have h := congrArg (PowerSeries.map φ) heq
  have hx : PowerSeries.map φ (PowerSeries.mk (fun n => (s n : ℚ))) =
      PowerSeries.mk (fun n => (s n : ℂ_[p])) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_intCast]
  rw [map_mul, hm, hm, hx] at h
  exact h

lemma rational_minimal_denominator {K : Type} [Field K]
    (s : PowerSeries K) (P Q : Polynomial K) (hQ : Q.coeff 0 = 1)
    (he : (Q : PowerSeries K) * s = P) :
    ∃ P Q : Polynomial K, IsCoprime P Q ∧ Q.coeff 0 = 1 ∧
      (Q : PowerSeries K) * s = P := by
  let Good := fun n : ℕ => ∃ A B : Polynomial K, B.natDegree = n ∧
    B.coeff 0 = 1 ∧ (B : PowerSeries K) * s = A
  have hex : ∃ n, Good n := ⟨Q.natDegree, P, Q, rfl, hQ, he⟩
  obtain ⟨A,B,hd,h0,hE⟩ := Nat.find_spec hex
  refine ⟨A, B, IsRelPrime.isCoprime ?_, h0, hE⟩
  intro f hf hg
  obtain ⟨U,hU⟩ := hf
  obtain ⟨V,hV⟩ := hg
  have hf0 : f.coeff 0 * V.coeff 0 = 1 := by
    rw [← Polynomial.mul_coeff_zero, ← hV, h0]
  have hc : f.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hf0
  have hf' : f ≠ 0 := by rintro rfl; exact hc (by simp)
  have hv : V ≠ 0 := by rintro rfl; simp at hf0
  have hfps : (f : PowerSeries K) ≠ 0 := mt Polynomial.coe_eq_zero_iff.mp hf'
  have hr : (V : PowerSeries K) * s = U := by
    apply mul_left_cancel₀ hfps
    rw [← mul_assoc, ← Polynomial.coe_mul, ← Polynomial.coe_mul, ← hU, ← hV, hE]
  have hv' : Good V.natDegree := by
    refine ⟨Polynomial.C (f.coeff 0) * U, Polynomial.C (f.coeff 0) * V,
      Polynomial.natDegree_C_mul hc, ?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, hf0]
    · rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc, hr]
  have hle : B.natDegree ≤ V.natDegree := hd.trans_le (Nat.find_min' hex hv')
  rw [hV, Polynomial.natDegree_mul hf' hv] at hle
  have hfd : f.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hfd]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)

lemma disk_norm_le_double {G H : PowerSeries ℂ_[p]}
    (h0 : PowerSeries.coeff 0 G = 1) (h1 : PowerSeries.coeff 0 H = 1)
    (hG : IsPadicEntire p (fun n => PowerSeries.coeff n G))
    (hH : IsPadicEntire p (fun n => PowerSeries.coeff n H))
    (P Q : Polynomial ℂ_[p])
    (he : (P : PowerSeries ℂ_[p]) * (G*H) =
      (Q : PowerSeries ℂ_[p]) * (PowerSeries.X * PowerSeries.derivative G * H -
      PowerSeries.X * PowerSeries.derivative H * G)) (r : PosReal) :
    ‖(isPadicEntire_poly P).toTateDisk r‖ ≤ 2 * ‖(isPadicEntire_poly Q).toTateDisk r‖ := by
  let g := hG.toTateDisk r
  let h := hH.toTateDisk r
  let a := (isPadicEntire_poly P).toTateDisk r
  let b := (isPadicEntire_poly Q).toTateDisk r
  have hgn : 0 < ‖g‖ := by
    have hg := TateDisk.term_le_norm g 0
    rw [show g.coeff 0 = 1 from h0, norm_one, pow_zero, mul_one] at hg
    exact zero_lt_one.trans_le hg
  have hhn : 0 < ‖h‖ := by
    have hh := TateDisk.term_le_norm h 0
    rw [show h.coeff 0 = 1 from h1, norm_one, pow_zero, mul_one] at hh
    exact zero_lt_one.trans_le hh
  have hdisk :
      a * (g*h) = b * (TateDisk.D g * h - TateDisk.D h * g) := by
    apply TateDisk.toPowerSeries_injective
    unfold a b g h
    rw [map_mul, map_mul, map_mul, disk_derivative_diff, disk_series, disk_series, disk_series,
      disk_series]
    exact he
  apply le_of_mul_le_mul_right _ (mul_pos hgn hhn)
  change ‖a‖ * (‖g‖ * ‖h‖) ≤ 2 * ‖b‖ * (‖g‖ * ‖h‖)
  rw [← TateDisk.norm_mul_eq g h, ← TateDisk.norm_mul_eq a, hdisk,
    TateDisk.norm_mul_eq b, TateDisk.norm_mul_eq g h]
  have hd := norm_sub_le (TateDisk.D g * h) (TateDisk.D h * g)
  rw [TateDisk.norm_mul_eq, TateDisk.norm_mul_eq] at hd
  have hb := hd.trans (add_le_add
    (mul_le_mul_of_nonneg_right (TateDisk.norm_D_le g) (norm_nonneg h))
    (mul_le_mul_of_nonneg_right (TateDisk.norm_D_le h) (norm_nonneg g)))
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg b)).trans (le_of_eq (by ring))

lemma disk_degree_of_norm_bound (P Q : Polynomial ℂ_[p])
    (h : ∀ r : PosReal, ‖(isPadicEntire_poly P).toTateDisk r‖ ≤
      2 * ‖(isPadicEntire_poly Q).toTateDisk r‖) :
    P.natDegree ≤ Q.natDegree := by
  by_contra! hlt
  have hp : P ≠ 0 := by rintro rfl; simp at hlt
  have hlead : 0 < ‖P.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  obtain ⟨B, hB, hu⟩ := isPadicEntire_poly Q 1 zero_lt_one
  have hc (n : ℕ) : ‖Q.coeff n‖ ≤ B := by
    simpa only [Polynomial.coeff_coe, one_pow, mul_one] using hu n
  let R := 1 + 2 * B / ‖P.leadingCoeff‖
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  let r : PosReal := ⟨R,zero_lt_one.trans_le hr⟩
  have hq : ‖(isPadicEntire_poly Q).toTateDisk r‖ ≤ B * R^Q.natDegree := by
    refine (TateDisk.norm_le_iff (by positivity)).mpr fun n => ?_
    rw [IsPadicEntire.toTateDisk_coeff, Polynomial.coeff_coe]
    by_cases hn : n ≤ Q.natDegree
    · exact mul_le_mul (hc n) (pow_le_pow_right₀ hr hn) (by positivity) hB
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hn), norm_zero, zero_mul]
      positivity
  have hl : ‖P.leadingCoeff‖ * R^P.natDegree ≤ 2 * (B * R^Q.natDegree) := by
    have hp := TateDisk.term_le_norm ((isPadicEntire_poly P).toTateDisk r) P.natDegree
    rw [IsPadicEntire.toTateDisk_coeff, Polynomial.coeff_coe, Polynomial.coeff_natDegree] at hp
    exact hp.trans ((h r).trans (mul_le_mul_of_nonneg_left hq (by norm_num)))
  have hsm := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hlt)
    (norm_nonneg P.leadingCoeff)).trans hl
  rw [pow_succ] at hsm
  have hR : ‖P.leadingCoeff‖ * R ≤ 2 * B := by
    apply le_of_mul_le_mul_right _ (show 0 < R^Q.natDegree by positivity)
    nlinarith only [hsm]
  unfold R at hR
  rw [mul_add, mul_one, mul_div_cancel₀ _ hlead.ne'] at hR
  linarith

theorem padic_log_difference_rational (s : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (hs : ∀ n, |(s n : ℝ)| ≤ C^n)
    {G H : PowerSeries ℂ_[p]} (h0 : PowerSeries.coeff 0 G = 1)
    (h1 : PowerSeries.coeff 0 H = 1)
    (hG : IsPadicEntire p (fun n => PowerSeries.coeff n G))
    (hH : IsPadicEntire p (fun n => PowerSeries.coeff n H))
    (he : PowerSeries.mk (fun n => (s n : ℂ_[p])) * (G*H) =
      PowerSeries.X * PowerSeries.derivative G * H -
      PowerSeries.X * PowerSeries.derivative H * G) :
    ∃ P Q : Polynomial ℂ_[p], IsCoprime P Q ∧ Q.coeff 0 = 1 ∧
      P.natDegree ≤ Q.natDegree ∧
      (Q : PowerSeries ℂ_[p]) * PowerSeries.mk (fun n => (s n : ℂ_[p])) = P := by
  obtain ⟨P₀,Q₀,hQ₀,hE₀⟩ :=
    disk_derivative_ratio_rational s C hC hs h0 h1 hG hH he
  obtain ⟨P,Q,hcop,hQ,hE⟩ := rational_minimal_denominator _ P₀ Q₀ hQ₀ hE₀
  refine ⟨P,Q,hcop,hQ,disk_degree_of_norm_bound P Q
    (disk_norm_le_double h0 h1 hG hH P Q ?_), hE⟩
  rw [← hE, mul_assoc, he]

end
end FullMoment

namespace FullMoment.Germ
open Dwork PowerSeries
open scoped Classical
noncomputable section

abbrev K := ℂ_[3]
abbrev Series := PowerSeries K

def Ent (u : Series) : Prop := IsPadicEntire 3 (fun n => coeff n u)
def value (u : Series) (z : K) := evalEntire (fun n => coeff n u) z

lemma recop (u : Series) : mk (fun n => coeff n u) = u := by
  ext
  rw [coeff_mk]

lemma Ent.mul {u v : Series} (hu : Ent u) (hv : Ent v) : Ent (u*v) := by
  have ht := IsPadicEntire.mul hu hv
  simp only [recop] at ht
  exact ht

lemma value_mul {u v : Series} (hu : Ent u) (hv : Ent v) (z : K) :
    value (u*v) z = value u z * value v z := by
  have ht := evalEntire_mul hu hv z
  simp only [recop] at ht
  exact ht

lemma Ent.sub {u v : Series} (hu : Ent u) (hv : Ent v) : Ent (u-v) := by
  intro R hR
  obtain ⟨A,hA,ha⟩ := hu R hR
  obtain ⟨B,hB,hb⟩ := hv R hR
  refine ⟨A+B, by positivity, fun n => ?_⟩
  dsimp only
  rw [map_sub]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)) ?_
  rw [add_mul]
  exact add_le_add (ha n) (hb n)

lemma Ent.der {u : Series} (hu : Ent u) : Ent (X * derivative u) := by
  intro R hR
  obtain ⟨A,hA,ha⟩ := hu R hR
  refine ⟨A,hA,fun n => ?_⟩
  dsimp only
  cases n with
  | zero => simpa
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha (n+1))
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      simpa using IsUltrametricDist.norm_natCast_le_one K (n+1))

def Regular (z : K) (s : Series) : Prop :=
  ∃ u : Series, Ent u ∧ value u z ≠ 0 ∧ Ent (s*u)

lemma Regular.sub {z : K} {s t : Series} (hs : Regular z s) (ht : Regular z t) :
    Regular z (s-t) := by
  obtain ⟨u,hu,hu0,h1⟩ := hs
  obtain ⟨v,hv,hv0,h2⟩ := ht
  refine ⟨u*v, hu.mul hv, by rw [value_mul hu hv]; exact mul_ne_zero hu0 hv0, ?_⟩
  rw [show (s-t)*(u*v) = s*u*v - t*v*u by ring]
  exact (h1.mul hv).sub (h2.mul hu)

lemma Regular.vanish {z : K} {s : Series} (hs : Regular z s) {P Q : Polynomial K}
    (h : (Q : Series) * s = (P : Series)) (hz : Q.eval z = 0) : P.eval z = 0 := by
  obtain ⟨u,hu,hu0,h1⟩ := hs
  have he := congrArg (fun f : Series => value f z) (congrArg (fun t => t * u) h)
  rw [mul_assoc, value_mul (isPadicEntire_poly Q) h1, value_mul (isPadicEntire_poly P) hu,
    show value Q z = Q.eval z from evalEntire_poly Q z,
    show value P z = P.eval z from evalEntire_poly P z, hz, zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hu0

def atom (z : K) (m : ℤ) : Series :=
  mk fun n => if n = 0 then 0 else (m:K) * (z⁻¹)^n

@[simp] lemma atom_zero (z : K) : atom z 0 = 0 := by
  ext n
  simp [atom]

lemma atom_mul (z : K) (hz : z ≠ 0) (m : ℤ) :
    (X - C z) * atom z m = -C (m:K) * X := by
  rw [sub_mul, neg_mul]
  ext n
  cases n with
  | zero => simp [atom, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [map_sub, coeff_succ_X_mul, coeff_C_mul, map_neg, coeff_C_mul, coeff_X]
    simp only [atom, coeff_mk, Nat.succ_ne_zero, ite_false,
      Nat.add_eq_right, pow_succ]
    by_cases hn : n = 0
    · simp [hn]
      field_simp
    · rw [ite_eq_right hn, ite_eq_right hn]
      field_simp
      ring

lemma regular_atom {z x : K} (hz : z ≠ 0) (h : x ≠ z) (m : ℤ) :
    Regular x (atom z m) := by
  let P := Polynomial.X - Polynomial.C z
  have he : (P:Series) = X - C z := by simp [P]
  refine ⟨P, isPadicEntire_poly P, ?_, ?_⟩
  · rw [show value P x = P.eval x from evalEntire_poly P x]
    simpa [P] using sub_ne_zero.mpr h
  · rw [mul_comm, he, atom_mul z hz]
    simpa only [Polynomial.coe_mul, Polynomial.coe_neg, Polynomial.coe_C, Polynomial.coe_X] using
      (show Ent ((-Polynomial.C (m:K) * Polynomial.X : Polynomial K) : Series) from
      isPadicEntire_poly _)

end
end FullMoment.Germ

namespace FullMoment.Germ
open Dwork PowerSeries
open scoped Classical
noncomputable section

lemma scale_atom (z : K) (m : ℤ) : atom z m = C (m:K) * atom z 1 := by
  ext n
  rw [coeff_C_mul]
  simp only [atom, coeff_mk, Int.cast_one]
  split <;> simp

lemma linear_der (z : K) (hz : z ≠ 0) :
    X * derivative (oneSubInvX z) = -atom z 1 * oneSubInvX z := by
  have he : oneSubInvX z = -C z⁻¹ * (X - C z) := by
    rw [oneSubInvX, mul_sub, neg_mul, neg_mul, ← map_mul, inv_mul_cancel₀ hz, map_one]
    ring
  have h := atom_mul z hz 1
  rw [Int.cast_one, map_one] at h
  rw [oneSubInvX, map_sub, derivative_one, derivative_C_mul_X]
  rw [← show oneSubInvX z = 1 - C z⁻¹ * X from rfl, he]
  linear_combination -C z⁻¹ * h

lemma linear_pow_der (z : K) (hz : z ≠ 0) (n : ℕ) :
    X * derivative (oneSubInvX z ^ n) =
      -(C (n:K) * atom z 1) * oneSubInvX z ^ n := by
  rw [X_mul_derivative_pow_eq (linear_der z hz)]
  ring

lemma linear_factor_der (z : K) (hz : z ≠ 0) (n : ℕ) (u : Series) :
    X * derivative (oneSubInvX z ^ n * u) =
      (oneSubInvX z ^ n) * (X * derivative u - C (n:K) * atom z 1 * u) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination u * linear_pow_der z hz n

def LogDiff (G H s : Series) : Prop :=
  s * (G*H) = X * derivative G * H - X * derivative H * G

lemma LogDiff.residual {u v s : Series} {z : K} (hz : z ≠ 0) (m n : ℕ)
    (hd : LogDiff (oneSubInvX z ^ m * u) (oneSubInvX z ^ n * v) s) :
    LogDiff u v (s - atom z ((n:ℤ) - m)) := by
  unfold LogDiff at hd ⊢
  rw [linear_factor_der z hz, linear_factor_der z hz] at hd
  rw [scale_atom, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m (oneSubInvX_ne_zero z))
    (pow_ne_zero n (oneSubInvX_ne_zero z)))
  linear_combination hd

def HasOrder (u : Series) (z : K) (n : ℕ) : Prop :=
  ∃ v : Series, Ent v ∧ value v z ≠ 0 ∧ u = oneSubInvX z ^ n * v

lemma hasOrder_exists {u : Series} (hu : Ent u) (h0 : coeff 0 u = 1)
    {z : K} (hz : z ≠ 0) : ∃ n, HasOrder u z n := by
  obtain ⟨n,h,hh,_,hne,he⟩ := exists_vanishingOrder hu h0 hz
  rw [recop] at he
  refine ⟨n, mk h, ?_, ?_, he⟩
  · simpa only [Ent, coeff_mk] using hh
  · simpa only [value, coeff_mk] using hne

lemma hasOrder_unique {u : Series} {z : K} (hz : z ≠ 0)
    {m n : ℕ} (hm : HasOrder u z m) (hn : HasOrder u z n) :
    m = n := by
  obtain ⟨v,hv,hvz,he⟩ := hm
  obtain ⟨w,hw,hwz,hf⟩ := hn
  apply vanishingOrder_unique (g := fun i => coeff i u) hv hw hz hvz hwz
  · simpa only [recop] using he
  · simpa only [recop] using hf

lemma LogDiff.regular_sub {G H s : Series} (hd : LogDiff G H s)
    {z : K} (hz : z ≠ 0) {m n : ℕ} (hg : HasOrder G z m) (hh : HasOrder H z n) :
    Regular z (s - atom z ((n:ℤ)-m)) := by
  obtain ⟨u,hu,hu0,rfl⟩ := hg
  obtain ⟨v,hv,hv0,rfl⟩ := hh
  refine ⟨u*v,hu.mul hv,by rw [value_mul hu hv]; exact mul_ne_zero hu0 hv0,?_⟩
  have he := LogDiff.residual hz m n hd
  unfold LogDiff at he
  rw [he]
  exact (hu.der.mul hv).sub (hv.der.mul hu)

end
end FullMoment.Germ

namespace FullMoment.Germ
open Dwork PowerSeries Finset
open scoped Classical
noncomputable section

lemma Regular.zero (z : K) : Regular z 0 := by
  refine ⟨1,?_,?_,?_⟩
  · simpa using (show Ent ((1:Polynomial K) : Series) from isPadicEntire_poly 1)
  · have he : value ((1:Polynomial K):Series) z = Polynomial.eval z 1 := evalEntire_poly _ _
    simp only [Polynomial.coe_one, Polynomial.eval_one] at he
    rw [he]
    exact one_ne_zero
  · simpa using (show Ent ((0:Polynomial K) : Series) from isPadicEntire_poly 0)

lemma atom_pole {z : K} (hz : z ≠ 0) {m : ℤ} (h : Regular z (atom z m)) : m = 0 := by
  have he : ((Polynomial.X - Polynomial.C z : Polynomial K) : Series) * atom z m =
      ((-Polynomial.C (m:K) * Polynomial.X : Polynomial K) : Series) := by
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_mul,
        Polynomial.coe_X, Polynomial.coe_neg, Polynomial.coe_C, atom_mul z hz]
  have hv := h.vanish he (by simp)
  simpa [hz] using hv

def Proper (s : Series) (Q : Polynomial K) : Prop :=
  ∃ P : Polynomial K, P.natDegree ≤ Q.natDegree ∧ (Q:Series) * s = (P:Series)

def PoleData (s : Series) (μ : K → ℤ) : Prop :=
  ∀ z : K, z ≠ 0 → Regular z (s - atom z (μ z))

lemma Proper.remove {s : Series} {Q : Polynomial K} (h : Proper s Q)
    (h0 : Q.coeff 0 ≠ 0) {z : K} (hz : z ≠ 0) (hroot : Q.IsRoot z)
    (m : ℤ) (hr : Regular z (s - atom z m)) :
    ∃ q : Polynomial K, q.coeff 0 ≠ 0 ∧ q.natDegree < Q.natDegree ∧
      Proper (s - atom z m) q := by
  obtain ⟨P,hP,he⟩ := h
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hq, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
      ← Polynomial.coeff_zero_eq_eval_zero q] at h0
    exact right_ne_zero_of_mul h0
  have hq' : q ≠ 0 := fun h => hq0 (by simp [h])
  let V := Polynomial.X - Polynomial.C z
  have hv : V ≠ 0 := Polynomial.X_sub_C_ne_zero z
  have hd : Q.natDegree = 1 + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hv hq', Polynomial.natDegree_X_sub_C]
  let T := P + Polynomial.C (m:K) * Polynomial.X * q
  have hT : (Q:Series) * (s - atom z m) = (T:Series) := by
    rw [mul_sub, he]
    unfold T
    rw [hq, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    linear_combination -(q:Series) * atom_mul z hz m
  have hTd : T.natDegree ≤ Q.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le hP ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [hd]
    apply Nat.add_le_add_right
    refine Polynomial.natDegree_mul_le.trans ?_
    simp
  obtain ⟨R,hR⟩ := Polynomial.dvd_iff_isRoot.mpr
    (show T.IsRoot z from hr.vanish hT hroot)
  refine ⟨q, hq0, by omega, R, ?_, ?_⟩
  · by_cases hR0 : R = 0
    · simp [hR0]
    rw [hR, Polynomial.natDegree_mul hv hR0, Polynomial.natDegree_X_sub_C, hd] at hTd
    omega
  · rw [hq, Polynomial.coe_mul, mul_assoc, hR, Polynomial.coe_mul] at hT
    refine mul_left_cancel₀ ?_ hT
    intro hzero
    have hc := congrArg (coeff 1) hzero
    simp at hc

lemma PoleData.remove {s : Series} {μ : K → ℤ} (h : PoleData s μ) (z : K) (hz : z ≠ 0) :
    PoleData (s - atom z (μ z)) (fun x => if x = z then 0 else μ x) := by
  intro x hx
  by_cases he : x = z
  · subst x
    simpa using h z hz
  · dsimp only
    rw [ite_eq_right he, sub_right_comm]
    exact (h x hx).sub (regular_atom hz he _)

lemma Proper.constant_zero {s : Series} {Q : Polynomial K} (h : Proper s Q)
    (h0 : Q.coeff 0 ≠ 0) (hs : coeff 0 s = 0) (hd : Q.natDegree = 0) : s = 0 := by
  obtain ⟨P,hP,he⟩ := h
  have hc := congrArg (coeff 0) he
  rw [Polynomial.coeff_coe, coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
    hs, mul_zero] at hc
  have hq : (Q:Series) ≠ 0 := by
    intro hz
    have hh := congrArg (coeff 0) hz
    rw [map_zero (coeff 0), Polynomial.coeff_coe] at hh
    exact h0 hh
  rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0), ← hc,
    map_zero, Polynomial.coe_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hq

lemma Proper.expansion {s : Series} {μ : K → ℤ} (hs : coeff 0 s = 0)
    (hp : PoleData s μ) (Q : Polynomial K) (h0 : Q.coeff 0 ≠ 0) (h : Proper s Q) :
    ∃ S : Finset K, (∀ x, x ∈ S ↔ x ≠ 0 ∧ μ x ≠ 0) ∧ s = ∑ x ∈ S, atom x (μ x) := by
  induction Q using WellFounded.induction (measure (fun q : Polynomial K => q.natDegree)).wf
    generalizing s μ with
  | h Q ih =>
    by_cases hd : Q.natDegree = 0
    · have he := h.constant_zero h0 hs hd
      refine ⟨∅, fun z => ?_, by simpa using he⟩
      simp only [notMem_empty, false_iff, not_and, not_not]
      intro hz
      apply atom_pole hz
      have ht := (Regular.zero z).sub (hp z hz)
      simpa only [he, sub_sub_cancel] using ht
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root Q (by
      intro he
      exact hd (by rw [Polynomial.natDegree, he]; rfl))
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      rw [Polynomial.coeff_zero_eq_eval_zero] at h0
      exact h0 hz
    obtain ⟨q,hq0,hqd,hr⟩ := h.remove h0 hz0 hz (μ z) (hp z hz0)
    have hzero : coeff 0 (s-atom z (μ z)) = 0 := by rw [map_sub, hs]; simp [atom]
    obtain ⟨S,hS,he⟩ := ih q hqd hzero (hp.remove z hz0) hq0 hr
    have hzS : z ∉ S := by simp [hS]
    have hse : s - atom z (μ z) = ∑ x ∈ S, atom x (μ x) := by
      refine he.trans (sum_congr rfl fun x hx => ?_)
      have hxz : x ≠ z := by rintro rfl; exact hzS hx
      simp [hxz]
    by_cases hm : μ z = 0
    · refine ⟨S, fun x => ?_, by simpa [hm] using hse⟩
      by_cases h : x = z <;> simp [hS,h,hm]
    · refine ⟨insert z S, fun x => ?_, ?_⟩
      · by_cases h : x = z <;> simp [hS,h,hm,hz0]
      · rw [sum_insert hzS, ← hse]
        abel

end
end FullMoment.Germ

namespace FullMoment.Germ
open Dwork PowerSeries Finset
open scoped Classical
noncomputable section

def orderAt (u : Series) (z : K) : ℕ :=
  if h : ∃ n, HasOrder u z n then h.choose else 0

lemma HasOrder.order_eq {u : Series} {z : K} {n : ℕ} (h : HasOrder u z n) (hz : z ≠ 0) :
    orderAt u z = n := by
  have h₁ : ∃ m, HasOrder u z m := ⟨n,h⟩
  rw [orderAt, dite_eq_left h₁]
  exact hasOrder_unique hz h₁.choose_spec h

lemma orderAt_spec {u : Series} (hu : Ent u) (h0 : coeff 0 u = 1)
    {z : K} (hz : z ≠ 0) : HasOrder u z (orderAt u z) := by
  obtain ⟨m,hm⟩ := hasOrder_exists hu h0 hz
  rwa [hm.order_eq hz]

def weight (G H : Series) (z : K) : ℤ := (orderAt H z : ℤ) - orderAt G z

lemma LogDiff.poles {G H s : Series} (hd : LogDiff G H s)
    (h0 : coeff 0 G = 1) (h1 : coeff 0 H = 1) (hG : Ent G) (hH : Ent H) :
    PoleData s (weight G H) :=
  fun _ hz => hd.regular_sub hz (orderAt_spec hG h0 hz) (orderAt_spec hH h1 hz)

theorem signed_expansion {G H : Series}
    (h0 : coeff 0 G = 1) (h1 : coeff 0 H = 1) (hG : Ent G) (hH : Ent H)
    (s : ℕ → ℤ) (hs : s 0 = 0) {B : ℝ} (hB : 1 ≤ B) (hb : ∀ j, |(s j : ℝ)| ≤ B^j)
    (hd : LogDiff G H (mk fun n => (s n : K))) :
    ∃ S : Finset K, (∀ z, z ∈ S ↔ z ≠ 0 ∧ weight G H z ≠ 0) ∧
    ∀ j : ℕ, 0 < j → (s j : K) = ∑ z ∈ S, (weight G H z : K) * (z⁻¹)^j := by
  obtain ⟨P,Q,_,hQ,hP,he⟩ := padic_log_difference_rational s B hB hb h0 h1 hG hH hd
  have hpr : Proper (mk fun n => (s n : K)) Q := ⟨P,hP,he⟩
  have h' : coeff 0 (mk fun n => (s n : K)) = 0 := by simp [hs]
  obtain ⟨S,hS,hsum⟩ := hpr.expansion h' (hd.poles h0 h1 hG hH) _ (by rw [hQ]; exact one_ne_zero)
  refine ⟨S,hS,fun j hj => ?_⟩
  have hh := congrArg (coeff j) hsum
  simpa only [map_sum, atom, coeff_mk, ite_eq_right hj.ne'] using hh

lemma weighted_powers (S : Finset K) (m : K → ℕ) (x : K → ℂ) :
    ∃ a : Fin (∑ z ∈ S, m z) → ℂ,
      (∀ j : ℕ, ∑ z ∈ S, (m z : ℂ) * (x z)^j = ∑ i, (a i)^j) ∧
      (∀ i, ∃ z ∈ S, 0 < m z ∧ a i = x z) ∧
      (∀ z ∈ S, 0 < m z → ∃ i, a i = x z) := by
  let T := Σ z : ↥S, Fin (m z.val)
  have ht : Fintype.card T = ∑ z ∈ S, m z := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_coe_sort]
  let e : T ≃ Fin (∑ z ∈ S, m z) := Fintype.equivFinOfCardEq ht
  refine ⟨fun i => x (e.symm i).1.val, ?_, ?_, ?_⟩
  · intro j
    rw [← e.sum_comp]
    simp only [T, Equiv.symm_apply_apply, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact (sum_coe_sort S (fun z => (m z : ℂ) * (x z)^j)).symm
  · intro i
    exact ⟨_, (e.symm i).1.property, Nat.zero_lt_of_lt (e.symm i).2.isLt, rfl⟩
  · intro z hz hm
    exact ⟨e ⟨⟨z,hz⟩, ⟨0,hm⟩⟩, by simp only [Equiv.symm_apply_apply]⟩

structure Packet (s : ℕ → ℤ) (μ : K → ℤ) (e : K →+* ℂ) where
  S : Finset K
  mem : ∀ z, z ∈ S ↔ z ≠ 0 ∧ μ z ≠ 0
  pos : Fin (∑ z ∈ S, (μ z).toNat) → ℂ
  neg : Fin (∑ z ∈ S, (-μ z).toNat) → ℂ
  eqn : ∀ j : ℕ, 0 < j → (s j : ℂ) = (∑ i, pos i ^ j) - ∑ i, neg i ^ j
  locate : ∀ i, ∃ z : K, z ≠ 0 ∧ 0 < μ z ∧ pos i = e (z⁻¹)
  detect : ∀ z : K, z ≠ 0 → 0 < μ z → ∃ i, pos i = e (z⁻¹)

theorem packet_nonempty {G H : Series}
    (h0 : coeff 0 G = 1) (h1 : coeff 0 H = 1) (hG : Ent G) (hH : Ent H)
    (s : ℕ → ℤ) (hs : s 0 = 0) {B : ℝ} (hB : 1 ≤ B) (hb : ∀ j, |(s j : ℝ)| ≤ B^j)
    (hd : LogDiff G H (mk fun n => (s n : K))) (e : K →+* ℂ) :
    Nonempty (Packet s (weight G H) e) := by
  obtain ⟨S,mem,hsum⟩ := signed_expansion h0 h1 hG hH s hs hB hb hd
  let μ := weight G H
  obtain ⟨a,ha,hall,hpos⟩ := weighted_powers S (fun z => (μ z).toNat) (fun z => e (z⁻¹))
  obtain ⟨b,hb',_,_⟩ := weighted_powers S (fun z => (-μ z).toNat) (fun z => e (z⁻¹))
  refine ⟨⟨S,mem,a,b,?_,?_,?_⟩⟩
  · intro j hj
    have ht := congrArg e (hsum j hj)
    simp only [map_intCast, map_sum, map_mul, map_pow] at ht
    rw [ht, ← ha, ← hb', ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← sub_mul]
    congr 1
    change (μ z : ℂ) = ((μ z).toNat:ℂ) - ((-μ z).toNat:ℂ)
    exact_mod_cast (show μ z = ((μ z).toNat : ℤ) - ((-μ z).toNat : ℤ) by omega)
  · intro i
    obtain ⟨z,hz,hp,he⟩ := hall i
    exact ⟨z,((mem z).mp hz).1,by change 0 < μ z; change 0 < (μ z).toNat at hp; omega,he⟩
  · intro z hz h
    exact hpos z ((mem z).mpr ⟨hz,h.ne'⟩) (by change 0 < μ z at h; omega)

end
end FullMoment.Germ

namespace FullMoment.Germ
open Dwork PowerSeries Finset
open scoped Classical
noncomputable section

lemma fd_ent_one : Ent 1 := by
  simpa only [Ent, Polynomial.coe_one] using isPadicEntire_poly (p := 3) (1 : Polynomial K)

lemma fd_value_one (z : K) : value 1 z = 1 := by
  simpa only [value, Polynomial.coe_one, Polynomial.eval_one] using
    evalEntire_poly (1 : Polynomial K) z

lemma fd_entire_prod {ι : Type} (s : Finset ι) (u : ι → Series) (hu : ∀ i, Ent (u i)) :
    Ent (∏ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact fd_ent_one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hu i).mul ih

lemma fd_order_prod {ι : Type} (s : Finset ι) (u : ι → Series) (z : K)
    (m : ι → ℕ) (hu : ∀ i, HasOrder (u i) z (m i)) :
    HasOrder (∏ i ∈ s, u i) z (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact ⟨1, fd_ent_one, by rw [fd_value_one]; exact one_ne_zero, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,hv0,he⟩ := hu i
    obtain ⟨w,hw,hw0,he'⟩ := ih
    rw [prod_insert hi, sum_insert hi]
    refine ⟨v*w,hv.mul hw,?_,?_⟩
    · rw [value_mul hv hw]
      exact mul_ne_zero hv0 hw0
    · rw [he, he', pow_add]
      ring

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {I : ι → Type} {J : κ → Type}
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
    {w : ∀ i, I i → PosReal} {v : ∀ i, J i → PosReal}

abbrev FredFamily (w : ∀ i, I i → PosReal) :=
  ∀ i, WeightedC0 3 (I i) (w i) →L[K] WeightedC0 3 (I i) (w i)

def fdProduct (U : FredFamily w) : Series := ∏ i, fredholmDet (U i)

def fdTrace (U : FredFamily w) (n : ℕ) : K := ∑ i, nuclearTrace ((U i)^n)

def fdRank (U : FredFamily w) (z : K) (k : ℕ) : ℕ :=
  ∑ i, Module.finrank K (genEigenspace (U i) z k)

lemma fdProduct_zero (U : FredFamily w) : coeff 0 (fdProduct U) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, fdProduct, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_fredholmDet, fredholmCoeff_zero]

lemma fd_ent (U : FredFamily w) (hU : ∀ i, IsNuclear (U i)) : Ent (fdProduct U) := by
  apply fd_entire_prod
  intro i
  simpa only [Ent, coeff_fredholmDet] using (hU i).isPadicEntire_fredholmCoeff

lemma fd_derivative (U : FredFamily w) (hU : ∀ i, IsNuclear (U i)) :
    X * derivative (fdProduct U) =
      -(mk fun n => if n = 0 then 0 else fdTrace U n) * fdProduct U := by
  let a : ι → Series := fun i => -(mk fun n => if n = 0 then 0 else nuclearTrace ((U i)^n))
  have he : (∑ i, a i) = -(mk fun n => if n = 0 then 0 else fdTrace U n) := by
    ext n
    by_cases hn : n = 0 <;> simp [a, map_sum, hn, fdTrace, sum_neg_distrib]
  rw [← he]
  exact X_mul_derivative_prod_eq univ (fun i => fredholmDet (U i)) a
    (fun i _ => X_mul_derivative_fredholmDet (hU i))

theorem fd_logDiff (U : FredFamily w) (V : FredFamily v)
    (hU : ∀ i, IsNuclear (U i)) (hV : ∀ i, IsNuclear (V i)) :
    LogDiff (fdProduct U) (fdProduct V)
      (mk fun n => if n = 0 then 0 else fdTrace V n - fdTrace U n) := by
  have hs : (mk fun n => if n = 0 then 0 else fdTrace V n - fdTrace U n) =
      (mk fun n => if n = 0 then 0 else fdTrace V n) -
      (mk fun n => if n = 0 then 0 else fdTrace U n) := by
    ext n
    by_cases hn : n = 0 <;> simp [hn]
  rw [LogDiff, fd_derivative U hU, fd_derivative V hV, hs]
  ring

lemma fd_order_single {A : Type} [DecidableEq A] {b : A → PosReal}
    (u : WeightedC0 3 A b →L[K] WeightedC0 3 A b) (hu : IsNuclear u)
    {z : K} (hz : z ≠ 0) :
    ∃ m : ℕ, HasOrder (fredholmDet u) z m ∧ ∀ k ≥ m,
      FiniteDimensional K (genEigenspace u z k) ∧
      Module.finrank K (genEigenspace u z k) = m := by
  obtain ⟨m,f,hf,_,hn,he⟩ := exists_vanishingOrder
    hu.isPadicEntire_fredholmCoeff (fredholmCoeff_zero u) hz
  have ht : fredholmDet u = oneSubInvX z ^ m * mk f := he
  obtain ⟨hfd,hfin,hstab⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hf hn ht
  refine ⟨m, ⟨mk f, ?_, ?_, ht⟩, fun k hk => ?_⟩
  · simpa only [Ent, coeff_mk] using hf
  · simpa only [value, coeff_mk] using hn
  · rw [hstab k hk]
    exact ⟨hfd,hfin⟩

theorem fd_hasOrder (U : FredFamily w) (hU : ∀ i, IsNuclear (U i))
    {z : K} (hz : z ≠ 0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, HasOrder (fdProduct U) z (fdRank U z k) ∧
      ∀ i, FiniteDimensional K (genEigenspace (U i) z k) := by
  choose m hm ht using fun i => fd_order_single (U i) (hU i) hz
  refine ⟨∑ i, m i, fun k hk => ?_⟩
  have hl (i : ι) : m i ≤ k := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans hk
  refine ⟨?_,fun i => (ht i k (hl i)).1⟩
  have he : fdRank U z k = ∑ i, m i :=
    sum_congr rfl fun i _ => (ht i k (hl i)).2
  rw [he]
  exact fd_order_prod univ (fun i => fredholmDet (U i)) z m hm

theorem fd_regular_sub (U : FredFamily w) (V : FredFamily v)
    (hU : ∀ i, IsNuclear (U i)) (hV : ∀ i, IsNuclear (V i))
    {s : Series} (hd : LogDiff (fdProduct U) (fdProduct V) s) {z : K} (hz : z ≠ 0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Regular z (s - atom z ((fdRank V z k : ℤ) - fdRank U z k)) := by
  obtain ⟨a,ha⟩ := fd_hasOrder U hU hz
  obtain ⟨b,hb⟩ := fd_hasOrder V hV hz
  exact ⟨max a b, fun k hk => hd.regular_sub hz
    (ha k ((le_max_left _ _).trans hk)).1 (hb k ((le_max_right _ _).trans hk)).1⟩

end
end FullMoment.Germ
