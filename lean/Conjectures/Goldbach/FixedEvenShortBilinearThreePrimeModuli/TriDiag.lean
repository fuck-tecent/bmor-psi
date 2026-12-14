import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFirstPair
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.TauBound

/- TriDiagRows -/
section

/-! At a fixed product the two auxiliary prime sums and the outer modulus
all test divisibility of the same difference. This use of the divisor count
and the reciprocal sum follows the argument of the authors of
FixedEvenWideTwoSlopeGroupedPowerSaving.CorrDiag. -/

namespace Tri.Diag
open Finset

private def gap (x m n : ℕ) : ℕ := (↑(2*x : ℕ) - ↑(m*n : ℕ) : ℤ).natAbs

private theorem gap_iff (x m n q : ℕ) :
    Nat.ModEq q (m*n) (2*x) ↔ q ∣ gap x m n := by
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd]
  rfl

private theorem row_le (x m n q s : ℕ) :
    ‖row (2*x) q s n m‖ ≤
      (if s ∣ gap x m n then (1:ℝ) else 0) + (s:ℝ)⁻¹ := by
  have h₁ : ‖hit (2*x) (q*s) n m‖ ≤ (if s ∣ gap x m n then (1:ℝ) else 0) := by
    unfold hit
    simp only [gap_iff]
    split
    · next h => rw [ite_eq_left ((dvd_mul_left s q).trans h),norm_one]
    · rw [norm_zero]
      split <;> norm_num
  have h₂ : ‖hit (2*x) q n m‖ ≤ 1 := by
    unfold hit
    split <;> simp
  unfold row
  split
  · refine (norm_sub_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_div,Complex.norm_natCast,← one_div]
    exact div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg _)
  · rw [norm_zero]
    split <;> positivity

private theorem card_le {B : ℕ} {S : Finset ℕ} (hS : S ⊆ Ico B (2*B)) :
    (S.card:ℝ) ≤ B := by
  apply Nat.cast_le.mpr
  refine (card_le_card hS).trans ?_
  rw [Nat.card_Ico]
  omega

private theorem inv_sum {B : ℕ} (hB : 0 < B) {S : Finset ℕ} (hS : S ⊆ Ico B (2*B)) :
    (∑ s ∈ S, (s:ℝ)⁻¹) ≤ 1 := by
  have h := (Nat.cast_pos.mpr hB : (0:ℝ) < B)
  calc
    _ ≤ ∑ _ ∈ S, (B:ℝ)⁻¹ := sum_le_sum fun _ hs =>
      inv_anti₀ h (Nat.cast_le.mpr (mem_Ico.mp (hS hs)).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv]
      exact (div_le_one h).mpr (card_le hS)

private theorem block_le {x D : ℕ} {S : Finset ℕ} (hD : 0 < D)
    (hs : S ⊆ Ico D (2*D)) {a : ℕ → ℂ} (ha : ∀ s ∈ S, ‖a s‖ ≤ 1) (q m n : ℕ) :
    ‖block x q S a n m‖ ≤ ((S.filter fun s => s ∣ gap x m n).card:ℝ) + 1 := by
  calc
    _ ≤ ∑ s ∈ S, ((if s ∣ gap x m n then (1:ℝ) else 0) + (s:ℝ)⁻¹) := by
      refine norm_sum_le_of_le S fun s h => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha s h)).trans (row_le _ _ _ _ _)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_boole]
      exact add_le_add le_rfl (inv_sum hD hs)

private theorem block_zero {x m n q : ℕ} (hq : ¬q ∣ gap x m n) (S : Finset ℕ) (a : ℕ → ℂ) :
    block x q S a n m = 0 := by
  refine sum_eq_zero fun s _ => ?_
  have h : ¬ q*s ∣ gap x m n := fun hd => hq ((dvd_mul_right q s).trans hd)
  simp [row,hit,gap_iff,h,hq]

private theorem divisor_count {t : ℕ} (ht : t ≠ 0) (S : Finset ℕ) :
    ((S.filter (· ∣ t)).card : ℝ) ≤ t.divisors.card := by
  exact Nat.cast_le.mpr (card_le_card fun _ h => Nat.mem_divisors.mpr
    ⟨(mem_filter.mp h).2,ht⟩)

private theorem count_ineq {c w : ℝ} (hc : 0 ≤ c) (hw : 1 ≤ w) :
    c * (w + 1)^2 ≤ 4 * c * w^2 := by
  calc
    _ ≤ c * (2*w)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) hc
    _ = _ := by ring

theorem sum_block {x D Q : ℕ} {S T : Finset ℕ} (hD : 0 < D)
    (hs : S ⊆ Ico D (2*D)) (ht : T ⊆ Ico Q (2*Q))
    {a : ℕ → ℂ} (ha : ∀ s ∈ S, ‖a s‖ ≤ 1)
    {X : ℝ} (hX : 1 ≤ X) (htau : ∀ t : ℕ, 0 < t → t ≤ 10*x → (t.divisors.card : ℝ) ≤ X)
    {m n : ℕ} (hm : m*n ≤ 8*x) :
    (∑ q ∈ T, ‖block x q S a n m‖^2) ≤
      4 * X^3 + if m*n = 2*x then 4 * (Q:ℝ) * D^2 else 0 := by
  let t := gap x m n
  have hx := zero_le_one.trans hX
  calc
    _ = ∑ q ∈ T.filter (· ∣ t), ‖block x q S a n m‖^2 := by
      symm
      refine sum_subset (filter_subset _ _) fun q hq hf => ?_
      have hn : ¬q ∣ t := fun hd => hf (mem_filter.mpr ⟨hq,hd⟩)
      simp [block_zero hn S a]
    _ ≤ ∑ _q ∈ T.filter (· ∣ t), (((S.filter (· ∣ t)).card : ℝ) + 1)^2 :=
      sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (block_le hD hs ha q m n) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      split
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hD)
        have hct := (Nat.cast_le.mpr (card_filter_le T (· ∣ t)) : _ ≤ (T.card:ℝ)).trans
          (card_le ht)
        have hcs := (Nat.cast_le.mpr (card_filter_le S (· ∣ t)) : _ ≤ (S.card:ℝ)).trans
          (card_le hs)
        exact le_trans (by gcongr) (count_ineq (Nat.cast_nonneg Q) hd)
      · next h =>
        rw [add_zero]
        have ht0 : t ≠ 0 := by
          unfold t gap
          rw [Ne, Int.natAbs_eq_zero,sub_eq_zero, Nat.cast_inj]
          exact Ne.symm h
        have hsize : t ≤ 10*x := by
          unfold t gap
          omega
        have hb := htau t (Nat.pos_of_ne_zero ht0) hsize
        have hct := (divisor_count ht0 T).trans hb
        have hcs := (divisor_count ht0 S).trans hb
        exact le_trans (by gcongr) ((count_ineq hx hX).trans_eq (by ring))

end Tri.Diag

end

/- TriDiag -/
section

/-! Diagonal pairs after the first Cauchy inequality. Exact products equal
to 2x are counted by projecting to a divisor, separately from the nonzero
differences controlled in TriDiagRows. -/

namespace Tri
open Filter Finset
namespace Diag

private theorem tau_cut : ∀ᶠ x : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 10*x →
    (t.divisors.card : ℝ) ≤ L x ^ 10 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp Slope.tau_eventually
  filter_upwards [l_big B,l_big 1,eventually_ge_atTop 10] with x hx hl hx₀ t ht ht'
  have hpow : L x ≤ L x ^ 10 := by
    simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1 ≤ (10 : ℕ))
  refine hB _ (hx.trans hpow) t ht ?_
  rw [← pow_mul,l_pow]
  norm_num
  exact_mod_cast ht'.trans (by nlinarith : 10 * x ≤ x ^ 2)

private theorem exact_card {x : ℕ} (hx : 0 < x) (J : Finset (ℕ × ℕ)) :
    (J.filter fun z => z.2*z.1 = 2*x).card ≤ (2*x).divisors.card := by
  have hpos : 0 < 2*x := by omega
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hz).2 ▸ dvd_mul_left _ _, hpos.ne'⟩
  · rintro ⟨n,m⟩ h ⟨n',m'⟩ h' (e : n = n')
    subst n'
    have hm : m*n = 2*x := (mem_filter.mp h).2
    have hm' : m'*n = 2*x := (mem_filter.mp h').2
    have hn : 0 < n := Nat.pos_of_dvd_of_pos (hm ▸ dvd_mul_left n m) hpos
    exact Prod.ext rfl (Nat.mul_right_cancel hn (hm.trans hm'.symm))

variable {x D Q U : ℕ} {R : ℝ} {N : Finset ℕ}

private theorem grid_size (h : Scale x D Q U) (hr : ValidR x U R)
    (hn : N ⊆ Ico U (2*U)) :
    ((N ×ˢ wide R).card:ℝ) ≤ 4*x ∧ ∀ z ∈ N ×ˢ wide R, z.2*z.1 ≤ 8*x := by
  have hR : 0 < R := (half_pos h.m_pos).trans_le hr.1
  have hlim : (⌊4*R⌋₊:ℝ) ≤ 4 * M x U :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hr.2 (by norm_num))
  have hmul : (U:ℝ) * M x U = x := mul_div_cancel₀ _ h.u_pos.ne'
  constructor
  · have hc : N.card ≤ U := by
      refine (card_le_card hn).trans ?_
      rw [Nat.card_Ico]
      omega
    rw [card_product,Nat.cast_mul,wide,Nat.card_Icc,Nat.add_sub_cancel]
    exact (mul_le_mul (Nat.cast_le.mpr hc) hlim (Nat.cast_nonneg _) h.u_pos.le).trans_eq
      (by linarith only [hmul])
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    have hm : (z.2:ℝ) ≤ 4 * M x U :=
      (Nat.cast_le.mpr (mem_Icc.mp hz₂).2).trans hlim
    have hy : (z.1:ℝ) ≤ 2 * U := by exact_mod_cast (mem_Ico.mp (hn hz₁)).2.le
    have hh := mul_le_mul hm hy (Nat.cast_nonneg _) (by have := h.m_pos; positivity)
    exact_mod_cast (hh.trans_eq (by linarith only [hmul] :
      4*M x U * (2*U) = (8:ℝ)*x))

private theorem price (h : Scale x D Q U) (hL : 20 ≤ L x) :
    4 * (x:ℝ) * (4 * (L x ^ 10)^3) + L x ^ 10 * (4 * (Q:ℝ) * D^2) ≤
      budget x Q U / (L x)^1000 := by
  have h₁ : 1 ≤ L x := by linarith
  have h₀ : 0 < L x := zero_lt_one.trans_le h₁
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by have := h.hx; omega)
  have hq : (Q:ℝ) * D^2 ≤ x :=
    h.qdd.trans ((Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num : (0.698:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have he : L x ^ 1031 ≤ F Q U := by
    rw [l_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num :
      (0.000001:ℝ) * (1031:ℕ) ≤ 0.02730)).trans h.f_lower
  have hc : L x ^ 10 ≤ L x ^ 30 := pow_le_pow_right₀ h₁ (by decide)
  calc
    _ ≤ 4 * (x:ℝ) * (4 * (L x ^ 10)^3) + L x ^ 30 * (4 * (x:ℝ)) := by
      rw [mul_assoc (4:ℝ) (Q:ℝ)]
      gcongr
    _ = (x:ℝ) * L x ^ 30 * 20 := by ring
    _ ≤ (x:ℝ) * L x ^ 30 * L x := mul_le_mul_of_nonneg_left hL (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = (x:ℝ) * L x ^ 1031 := by ring
        _ ≤ (x:ℝ) * F Q U := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
        _ = budget x Q U := by
          have hu := h.u_pos
          have hp := h.q_pos
          unfold budget M F
          field_simp

theorem count (h : Scale x D Q U) (hr : ValidR x U R)
    (hL : 20 ≤ L x) (htau : ∀ t : ℕ, 0 < t → t ≤ 10*x → (t.divisors.card : ℝ) ≤ L x ^ 10)
    {T S : Finset ℕ} (ht : T ⊆ qset x Q) (hs : S ⊆ sset x D) (hn : N ⊆ Ico U (2*U))
    (a : ℕ → ℂ) (ha : ∀ s ∈ S, ‖a s‖ ≤ 1) :
    (∑ q ∈ T, ∑ n ∈ N, ‖pair x q S a n n R‖) ≤ budget x Q U / (L x)^1000 := by
  have h₁ : 1 ≤ L x := by linarith
  have h₀ : 0 < L x := zero_lt_one.trans_le h₁
  have hx : 0 < x := by have := h.hx; omega
  obtain ⟨hc,hm⟩ := grid_size h hr hn
  have hd : (((N ×ˢ wide R).filter (fun z => z.2*z.1 = 2*x)).card:ℝ) ≤ L x ^ 10 :=
    (Nat.cast_le.mpr (exact_card hx _)).trans (htau _ (by omega) (by omega))
  let J := N ×ˢ wide R
  calc
    _ ≤ ∑ q ∈ T, ∑ z ∈ J, ‖block x q S a z.1 z.2‖^2 := by
      refine sum_le_sum fun q _ => ?_
      rw [sum_product]
      refine sum_le_sum fun n _ => ?_
      rw [pair_eq_block]
      refine norm_sum_le_of_le _ fun m _ => ?_
      rw [norm_mul,norm_mul,norm_star,sq]
      exact mul_le_of_le_one_left (by positivity) (Wc_norm_le _)
    _ = ∑ z ∈ J, ∑ q ∈ T, ‖block x q S a z.1 z.2‖^2 := sum_comm
    _ ≤ ∑ z ∈ J, (4 * (L x ^ 10)^3 + if z.2*z.1 = 2*x then 4 * (Q:ℝ) * D^2 else 0) :=
      sum_le_sum fun z hz => sum_block h.hd (hs.trans (filter_subset _ _))
        (ht.trans (filter_subset _ _)) ha (one_le_pow₀ h₁) htau (hm z hz)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
        (mul_le_mul_of_nonneg_right hd (by positivity))) (price h hL)

end Diag

theorem diag_bound :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U : ℕ}, Scale x D Q U →
      ∀ {R : ℝ}, ValidR x U R → ∀ {T S N : Finset ℕ},
      T ⊆ qset x Q → S ⊆ sset x D → N ⊆ Ico U (2*U) →
      ∀ (a : ℕ → ℂ), (∀ s ∈ S, ‖a s‖ ≤ 1) →
      (∑ q ∈ T, ∑ n ∈ N, ‖pair x q S a n n R‖) ≤ budget x Q U / (L x)^1000 := by
  filter_upwards [l_big 20,Diag.tau_cut] with x hL htau
  intro D Q U h R hr T S N ht hs hn a ha
  exact Diag.count h hr hL htau ht hs hn a ha

end Tri

end
