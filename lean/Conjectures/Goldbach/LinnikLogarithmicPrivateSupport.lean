import Mathlib

-- 共享损失界由本团队第 3 路在 LinnikOrderGroupedSharedLoss 中独立证明。
namespace SharedOrderLoss
open Finset

private noncomputable def ord (p : ℕ) : ℕ := orderOf (2 : ZMod p)

private lemma ord_props {u J p k : ℕ} (hu : Odd u) (hJ : 2^J < u) (hp : p.Prime)
    (hk : k ∈ Icc 1 J) (hpk : p ∣ u-2^k) :
    0 < ord p ∧ p ∣ 2^(ord p)-1 ∧
      ∀ i ∈ Icc 1 J, p ∣ u-2^i → i % ord p = k % ord p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have box {i : ℕ} (hi : i ∈ Icc 1 J) : 2^i ≤ u :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp hi).2).trans hJ.le
  have hodd : ¬ 2 ∣ p := by
    intro hd
    apply hu.not_two_dvd_nat
    have hd' : 2 ∣ 2^k := dvd_pow_self 2 (Nat.ne_of_gt (mem_Icc.mp hk).1)
    simpa only [Nat.sub_add_cancel (box hk)] using dvd_add (hd.trans hpk) hd'
  have hf : IsOfFinOrder (2 : ZMod p) := by
    apply IsUnit.isOfFinOrder
    simpa only [Nat.cast_two] using
      (ZMod.isUnit_iff_coprime 2 p).2 (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
  refine ⟨hf.orderOf_pos, ?_, ?_⟩
  · apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub (show 1 ≤ 2 ^ ord p by exact Nat.one_le_pow _ _ (by decide)),
      Nat.cast_pow, Nat.cast_two, Nat.cast_one, sub_eq_zero]
    exact pow_orderOf_eq_one (2 : ZMod p)
  · have eqn {i : ℕ} (hi : i ∈ Icc 1 J) (hd : p ∣ u-2^i) :
        (u : ZMod p) = (2 : ZMod p)^i := by
      have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      rw [Nat.cast_sub (box hi), Nat.cast_pow, Nat.cast_two, sub_eq_zero] at h
      exact h
    intro i hi hd
    exact hf.pow_inj_mod.mp ((eqn hi hd).symm.trans (eqn hk hpk))

private lemma index_count {J d k : ℕ} (hd : 0 < d) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 J) (hm : ∀ i ∈ S, i % d = k % d) :
    S.card ≤ J / d + 1 := by
  have hinj : Set.InjOn (fun i : ℕ => i / d) (↑S : Set ℕ) := by
    intro i hi j hj hij
    change i / d = j / d at hij
    have hrem := (hm i hi).trans (hm j hj).symm
    calc
      i = i % d + d * (i / d) := (Nat.mod_add_div i d).symm
      _ = j % d + d * (j / d) := by rw [hrem, hij]
      _ = j := Nat.mod_add_div j d
  have hsub : S.image (fun i => i / d) ⊆ Iic (J / d) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_Iic.mpr ((Nat.le_div_iff_mul_le hd).mpr
      ((Nat.div_mul_le_self i d).trans (mem_Icc.mp (hS hi)).2))
  simpa only [card_image_iff.mpr hinj, Nat.card_Iic] using card_le_card hsub

private lemma order_below {J d k i : ℕ} (hk : k ∈ Icc 1 J) (hi : i ∈ Icc 1 J)
    (hne : i ≠ k) (he : i % d = k % d) : d < J := by
  obtain ⟨hk₁, hkJ⟩ := mem_Icc.mp hk
  obtain ⟨hi₁, hiJ⟩ := mem_Icc.mp hi
  by_contra! h
  have hsub : Nat.ModEq d (i - 1) (k - 1) :=
    Nat.ModEq.sub hi₁ hk₁ he (Nat.ModEq.refl 1)
  have heq := hsub.eq_of_lt_of_lt (by omega) (by omega)
  omega

private lemma swap_shared (I : Finset ℕ) (P : ℕ → Finset ℕ) :
    (∏ k ∈ I, (P k).prod id) =
      ∏ p ∈ I.biUnion P, p ^ (I.filter fun k => p ∈ P k).card := by
  calc
    _ = ∏ k ∈ I, ∏ p ∈ I.biUnion P, if p ∈ P k then p else 1 := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have he : (I.biUnion P).filter (fun p => p ∈ P k) = P k := by
        ext p
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hk, h⟩, h⟩⟩
      rw [← Finset.prod_filter, he] <;> rfl
    _ = _ := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Finset.prod_filter, Finset.prod_const]

private lemma per_group {J d : ℕ} (hd : 0 < d) (S : Finset ℕ) (cnt : ℕ → ℕ)
    (hcnt : ∀ p ∈ S, cnt p ≤ J / d + 1) (hp : ∀ p ∈ S, 0 < p)
    (hbound : S.prod id ≤ 2 ^ d) :
    (∏ p ∈ S, p ^ cnt p) ≤ 2 ^ (J + d) := by
  calc
    _ ≤ ∏ p ∈ S, p ^ (J / d + 1) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun p h => Nat.pow_le_pow_right (hp p h) (hcnt p h))
    _ = (S.prod id) ^ (J / d + 1) := Finset.prod_pow S _ id
    _ ≤ (2 ^ d) ^ (J / d + 1) := Nat.pow_le_pow_left hbound _
    _ ≤ 2 ^ (J + d) := by
      rw [← pow_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm d (J / d)]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.div_mul_le_self J d) d)

end SharedOrderLoss

open Finset SharedOrderLoss

private theorem ordered : (by
  classical
  exact
    ∀ u J : ℕ, Odd u → 1 ≤ J → 2^J < u →
      let I := Finset.Icc 1 J
      let D := fun k : ℕ => ((u-2^k).primeFactors.filter fun p =>
        ∃ i ∈ I, i ≠ k ∧ p ∣ (u-2^i)).prod id
      (∏ k ∈ I, D k) ≤ 2^(∑ d ∈ Finset.Ico 1 J, (J+d))) := by
  classical
  intro u J hu _ hJ I D
  let P := fun k : ℕ => (u-2^k).primeFactors.filter fun p =>
    ∃ i ∈ I, i ≠ k ∧ p ∣ (u-2^i)
  let S := I.biUnion P
  let cnt := fun p => (I.filter fun k => p ∈ P k).card
  have info (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ ord p ∈ Ico 1 J ∧ p ∣ 2^(ord p)-1 ∧ cnt p ≤ J/(ord p)+1 := by
    obtain ⟨k,hk,hpk⟩ := mem_biUnion.mp hp
    obtain ⟨hfac,i,hi,hne,hpi⟩ := mem_filter.mp hpk
    have hprime := Nat.prime_of_mem_primeFactors hfac
    obtain ⟨hpos,hdiv,he⟩ := ord_props hu hJ hprime hk (Nat.dvd_of_mem_primeFactors hfac)
    refine ⟨hprime,mem_Ico.mpr ⟨hpos,order_below hk hi hne (he i hi hpi)⟩,hdiv,?_⟩
    apply index_count (k:=k) hpos _ (filter_subset _ _)
    intro j hj
    obtain ⟨hj',hpj⟩ := mem_filter.mp hj
    exact he j hj' (Nat.dvd_of_mem_primeFactors (mem_filter.mp hpj).1)
  change (∏ k ∈ I, (P k).prod id) ≤ _
  rw [swap_shared]
  change (∏ p ∈ S, p ^ cnt p) ≤ _
  rw [← prod_fiberwise_of_maps_to (g:=ord) (t:=Ico 1 J)
    (s:=S) (fun p hp => (info p hp).2.1) (fun p => p ^ cnt p),← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
  intro d hd
  have hd' : 0 < d := (mem_Ico.mp hd).1
  let R := S.filter fun p => ord p = d
  have hpow : 0 < 2^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd'.ne')
  have hs : R ⊆ (2^d-1).primeFactors := by
    intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    have h := info p hp'
    exact Nat.mem_primeFactors.mpr ⟨h.1,he ▸ h.2.2.1,hpow.ne'⟩
  apply per_group hd' R cnt
  · intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    rw [← he]
    exact (info p hp').2.2.2
  · exact fun p hp => (info p (mem_filter.mp hp).1).1.pos
  have hdiv : R.prod id ∣ 2^d-1 :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  exact (Nat.le_of_dvd hpow hdiv).trans (Nat.sub_le _ _)

namespace LPS
open Finset Filter
noncomputable section

def rad (n : ℕ) : ℕ := n.primeFactors.prod (fun p => p)
def priv (u J k : ℕ) : ℕ :=
  let m := u-2^k
  (m.primeFactors.filter fun p => Odd (m.factorization p) ∧
    ∀ i ∈ Finset.Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i)).prod id
def hits (u J p : ℕ) := (Icc 1 J).filter fun i => p ∣ (u-2^i)
def shared (u J k : ℕ) : ℕ :=
  ((u-2^k).primeFactors.filter fun p => 2 ≤ (hits u J p).card).prod id
def len (δ : ℝ) (u : ℕ) := ⌊δ^2 * Real.log (u : ℝ) / (8 * Real.log 2)⌋₊
def ABC := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)

private theorem abc_rad_mul (m n : ℕ) : rad (m*n) ≤ rad m * rad n := by
  have hg : 0 < rad (m.gcd n) := by
    unfold rad
    exact Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  calc
    rad (m*n) = 1 * rad (m*n) := (one_mul _).symm
    _ ≤ rad (m.gcd n) * rad (m*n) := Nat.mul_le_mul_right _ hg
    _ = rad m * rad n :=
      Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n (fun p => p)

private theorem abc_rad_two (k : ℕ) : rad (2^k) ≤ 2 := by
  cases k with
  | zero => simp [rad]
  | succ j => simp [rad, Nat.primeFactors_pow_succ, Nat.prime_two.primeFactors]

theorem rad_large (habc : ABC) {δ : ℝ} (hd : 0 < δ) (_hd1 : δ < 1) :
    ∀ᶠ u : ℕ in atTop, Odd u → (rad u : ℝ) ≤ (u : ℝ)^(δ/16) →
    ∀ k : ℕ, 2^k < u → (u : ℝ)^(1-δ/4) ≤ (rad (u-2^k) : ℝ) := by
  obtain ⟨C, hC, hABC⟩ := habc (δ/32) (by positivity)
  have hbig : ∀ᶠ u : ℕ in atTop, C * (2 : ℝ)^(1+δ/32) < (u : ℝ)^(δ/8) :=
    ((tendsto_rpow_atTop (show 0 < δ/8 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  filter_upwards [hbig] with u hu
  intro hodd hrad k hk
  have h1 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from Nat.zero_lt_of_lt hk)
  have hp : 0 < (u : ℝ) := zero_lt_one.trans_le h1
  have hcop : Nat.Coprime (2^k) (u-2^k) :=
    (Nat.coprime_sub_self_right hk.le).mpr (hodd.coprime_two_left.pow_left k)
  have ha := hABC (2^k) (u-2^k) (by positivity) (Nat.sub_pos_of_lt hk) hcop
  rw [Nat.add_sub_of_le hk.le] at ha
  by_contra! hm
  have hn : rad (2^k * (u-2^k) * u) ≤ 2 * rad (u-2^k) * rad u := by
    refine (abc_rad_mul _ _).trans (Nat.mul_le_mul_right _ ?_)
    exact (abc_rad_mul _ _).trans (Nat.mul_le_mul_right _ (abc_rad_two k))
  have hr : (rad (2^k * (u-2^k) * u) : ℝ) ≤
      2 * (u : ℝ)^((1-δ/4)+δ/16) := by
    rw [Real.rpow_add hp, ← mul_assoc]
    refine le_trans (b := (2 : ℝ) * (rad (u-2^k) : ℝ) * (rad u : ℝ)) ?_ ?_
    · exact_mod_cast hn
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hm.le (by norm_num)) hrad
        (by positivity) (by positivity)
  have he : δ/8 + ((1-δ/4)+δ/16)*(1+δ/32) ≤ 1 := by
    nlinarith [sq_nonneg δ]
  apply (lt_irrefl (u : ℝ))
  calc
    (u : ℝ) ≤ _ := ha
    _ ≤ C * (2 * (u : ℝ)^((1-δ/4)+δ/16))^(1+δ/32) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr (by positivity)) hC.le
    _ = C * (2 : ℝ)^(1+δ/32) * (u : ℝ)^(((1-δ/4)+δ/16)*(1+δ/32)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
        ← Real.rpow_mul hp.le, mul_assoc]
    _ < (u : ℝ)^(δ/8) * (u : ℝ)^(((1-δ/4)+δ/16)*(1+δ/32)) :=
      mul_lt_mul_of_pos_right hu (by positivity)
    _ ≤ (u : ℝ) := by
      rw [← Real.rpow_add hp]
      exact (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq (Real.rpow_one _)

theorem priv_factor {u J k : ℕ} (hk : k ∈ Icc 1 J) (hu : 2^k < u) :
    (rad (u-2^k))^2 ≤ (u-2^k) * (priv u J k * shared u J k) := by
  have hn : u - 2^k ≠ 0 := (Nat.sub_pos_of_lt hu).ne'
  conv_rhs =>
    lhs
    rw [Nat.prod_primeFactors_pow_factorization hn]
  simp only [rad, priv, shared, Finset.prod_filter, id_eq, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hpr.pos
  have he := hpr.factorization_pos_of_dvd hn hd
  by_cases hbig : 2 ≤ (u - 2^k).factorization p
  · refine (Nat.pow_le_pow_right hpos hbig).trans (Nat.le_mul_of_pos_right _ ?_)
    exact Nat.mul_pos (by split <;> omega) (by split <;> omega)
  have h1 : (u - 2^k).factorization p = 1 := by omega
  refine (pow_two p).le.trans (Nat.mul_le_mul ?_ ?_)
  · simp only [h1, pow_one, le_refl]
  by_cases hs : 2 ≤ (hits u J p).card
  · rw [ite_eq_left hs]
    exact Nat.le_mul_of_pos_left _ (by split <;> omega)
  have hpv : Odd ((u - 2^k).factorization p) ∧
      ∀ i ∈ Icc 1 J, i ≠ k → ¬ p ∣ (u - 2^i) := by
    refine ⟨by rw [h1]; exact ⟨0, rfl⟩, ?_⟩
    intro i hi hik hdi
    apply hs
    unfold hits
    exact Finset.one_lt_card.mpr
      ⟨i, Finset.mem_filter.mpr ⟨hi, hdi⟩, k, Finset.mem_filter.mpr ⟨hk, hd⟩, hik⟩
  simp only [ite_eq_left hpv, ite_eq_right hs, mul_one, le_refl]

private theorem lps_len_mul_log {δ : ℝ} {u : ℕ} (hu : 2 ≤ u) :
    (len δ u : ℝ) * (8 * Real.log 2) ≤ δ ^ 2 * Real.log (u : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : (1 : ℝ) < u := by exact_mod_cast (show 1 < u by omega)
  have h₀ := Real.log_pos h₁
  apply (le_div_iff₀ (by positivity : 0 < 8 * Real.log 2)).mp
  unfold len
  exact Nat.floor_le (by positivity)

theorem len_lt {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1) {u : ℕ} (hu : 2 ≤ u) :
    2^(len δ u) < u := by
  have h₁ : (1 : ℝ) < u := by exact_mod_cast (show 1 < u by omega)
  have h₀ := Real.log_pos h₁
  have hδ : δ ^ 2 < 8 := by
    rw [sq]
    linarith [mul_lt_mul_of_pos_right hd1 hd]
  have hlt : (2 : ℝ) ^ (len δ u) < (u : ℝ) := by
    refine (Real.log_lt_log_iff (by positivity : 0 < (2 : ℝ) ^ (len δ u)) (by linarith : 0 < (u : ℝ))).mp ?_
    rw [Real.log_pow]
    refine lt_of_mul_lt_mul_left ?_ (by norm_num : (0 : ℝ) ≤ 8)
    calc
      _ = (len δ u : ℝ) * (8 * Real.log 2) := by ring
      _ ≤ δ ^ 2 * Real.log (u : ℝ) := lps_len_mul_log hu
      _ < 8 * Real.log (u : ℝ) := mul_lt_mul_of_pos_right hδ h₀
  exact_mod_cast hlt

private theorem lps_len_sum (J : ℕ) :
    (∑ d ∈ Ico 1 J, (J + d)) ≤ J * (J + J) := by
  calc
    _ ≤ ∑ _d ∈ Ico 1 J, (J + J) := Finset.sum_le_sum fun d hd =>
      Nat.add_le_add_left (le_of_lt (Finset.mem_Ico.mp hd).2) J
    _ = (J - 1) * (J + J) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem bad_card {δ : ℝ} (hd : 0 < δ) (_hd1 : δ < 1) {u : ℕ} (hu : 2 ≤ u) {r : ℕ}
    (h : ((u:ℝ)^(δ/2:ℝ))^r ≤ (2:ℝ)^(∑ d ∈ Ico 1 (len δ u), (len δ u + d))) :
    (r:ℝ) ≤ δ * (len δ u : ℝ) := by
  have h₁ : (1 : ℝ) < u := by exact_mod_cast (show 1 < u by omega)
  have hu₀ : 0 < (u : ℝ) := by linarith
  have h₀ := Real.log_pos h₁
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_rpow hu₀, Real.log_pow] at hl
  let J := len δ u
  have hs : ((∑ d ∈ Ico 1 J, (J + d) : ℕ) : ℝ) ≤ (J : ℝ) * (J + (J : ℝ)) := by
    exact_mod_cast lps_len_sum J
  refine le_of_mul_le_mul_right ?_ (show 0 < δ / 2 * Real.log (u : ℝ) by positivity)
  calc
    (r : ℝ) * (δ / 2 * Real.log (u : ℝ)) ≤ ((∑ d ∈ Ico 1 J, (J + d) : ℕ) : ℝ) * Real.log 2 := hl
    _ ≤ (J : ℝ) * (J + (J : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hs h₂.le
    _ = (J : ℝ) / 4 * (J * (8 * Real.log 2)) := by ring
    _ ≤ (J : ℝ) / 4 * (δ ^ 2 * Real.log (u : ℝ)) :=
      mul_le_mul_of_nonneg_left (lps_len_mul_log (δ := δ) hu) (by positivity)
    _ ≤ (J : ℝ) / 2 * (δ ^ 2 * Real.log (u : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]) (by positivity)
    _ = δ * (len δ u : ℝ) * (δ / 2 * Real.log (u : ℝ)) := by unfold J; ring

theorem good_count {J : ℕ} {δ X Y : ℝ} {P D : ℕ → ℕ}
    (hD : ∀ k ∈ Icc 1 J, 1 ≤ D k)
    (hsmall : ∀ k ∈ Icc 1 J, (P k:ℝ) < X → Y ≤ (D k:ℝ))
    (hY : 0 ≤ Y)
    (hprod : (∏ k ∈ Icc 1 J, D k) ≤ 2^(∑ d ∈ Ico 1 J, (J+d)))
    (hcount : ∀ r : ℕ, Y^r ≤ (2:ℝ)^(∑ d ∈ Ico 1 J, (J+d)) → (r:ℝ) ≤ δ*(J:ℝ)) :
    (1-δ)*(J:ℝ) ≤ (((Icc 1 J).filter fun k => X ≤ (P k:ℝ)).card : ℝ) := by
  let good := (Icc 1 J).filter fun k => X ≤ (P k : ℝ)
  let bad := (Icc 1 J).filter fun k => ¬ X ≤ (P k : ℝ)
  have hbad : (bad.card : ℝ) ≤ δ * (J : ℝ) := by
    apply hcount
    calc
      Y ^ bad.card = ∏ _k ∈ bad, Y := by rw [Finset.prod_const]
      _ ≤ ∏ k ∈ Icc 1 J, (D k : ℝ) := by
        refine Finset.prod_mono_of_subset_of_one_le₀ (Finset.filter_subset _ _)
          (fun _ _ => hY) ?_ ?_
        · intro k hk
          obtain ⟨hkJ, hlt⟩ := Finset.mem_filter.mp hk
          exact hsmall k hkJ (lt_of_not_ge hlt)
        · intro k hk _
          exact_mod_cast hD k hk
      _ ≤ (2 : ℝ) ^ (∑ d ∈ Ico 1 J, (J+d)) := by
        rw [← Nat.cast_prod]
        exact_mod_cast hprod
  have hsplit : good.card + bad.card = J := by
    calc
      good.card + bad.card = (Icc 1 J).card :=
        Finset.card_filter_add_card_filter_not (s := Icc 1 J) (fun k => X ≤ (P k : ℝ))
      _ = J := by simp [Nat.card_Icc]
  have htotal : (good.card : ℝ) + (bad.card : ℝ) = (J : ℝ) := by
    exact_mod_cast hsplit
  change (1 - δ) * (J : ℝ) ≤ (good.card : ℝ)
  linarith only [htotal, hbad]

theorem shared_est {u J : ℕ} (ho : Odd u) (hu : 2^J < u) :
    (∏ k ∈ Icc 1 J, shared u J k) ≤ 2^(∑ d ∈ Ico 1 J, (J+d)) := by
  by_cases hJ : 1 ≤ J
  · refine le_trans ?_ (ordered u J ho hJ hu)
    refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
    intro k _
    refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun _ _ => Nat.zero_le _) ?_
    · intro p hp
      obtain ⟨hm,hh⟩ := mem_filter.mp hp
      obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp (show 1 < (hits u J p).card from hh)
      obtain ⟨hi',hpi⟩ := mem_filter.mp hi
      obtain ⟨hj',hpj⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hm,?_⟩
      by_cases he : i = k
      · exact ⟨j,hj',fun e => hn (he.trans e.symm),hpj⟩
      · exact ⟨i,hi',he,hpi⟩
    · exact fun p hp _ => Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1
  · have h0 : J = 0 := by omega
    simp [h0]

theorem small_forces_loss {u J k : ℕ} {δ : ℝ} (hk : k ∈ Icc 1 J) (hu : 2^k < u)
    (hr : (u:ℝ)^(1-δ/4) ≤ (rad (u-2^k):ℝ))
    (hbad : (priv u J k:ℝ) < (u:ℝ)^(1-δ)) :
    (u:ℝ)^(δ/2) ≤ (shared u J k:ℝ) := by
  have hx : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u from Nat.zero_lt_of_lt hu)
  have hp := priv_factor hk hu
  have hle : (rad (u-2^k):ℝ)^2 ≤ (u:ℝ)*((priv u J k:ℝ)*(shared u J k:ℝ)) := by
    exact_mod_cast hp.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  apply le_of_mul_le_mul_left _ (show 0 < (u:ℝ)*(u:ℝ)^(1-δ) by positivity)
  calc
    _ = ((u:ℝ)^(1-δ/4))^2 := by
      rw [← Real.rpow_mul_natCast hx.le,mul_comm (u:ℝ) ((u:ℝ)^(1-δ)),← Real.rpow_add_one hx.ne',← Real.rpow_add hx]
      congr 1
      push_cast
      ring
    _ ≤ (rad (u-2^k):ℝ)^2 := pow_le_pow_left₀ (by positivity) hr _
    _ ≤ _ := hle.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad.le hx.le) (by positivity))

theorem result (habc : ABC) {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ U : ℕ, ∀ u ≥ U, Odd u →
      (rad u : ℝ) ≤ (u : ℝ)^(δ/16) →
      (1-δ)*(len δ u : ℝ) ≤
        (((Icc 1 (len δ u)).filter fun k =>
          (u : ℝ)^(1-δ) ≤ (priv u (len δ u) k : ℝ)).card : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [rad_large habc hd hd1,eventually_ge_atTop 2] with u hr hu
  intro ho hrad
  have ht := len_lt hd hd1 hu
  refine good_count (D:=shared u (len δ u)) (Y:=(u:ℝ)^(δ/2)) ?_ ?_ (by positivity)
    (shared_est ho ht) (fun r => bad_card hd hd1 hu)
  · intro k _
    exact prod_pos fun p hp => Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1
  · intro k hk
    have hu' : 2^k < u := (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp hk).2).trans_lt ht
    exact small_forces_loss hk hu' (hr ho hrad k hu')

end
end LPS

theorem Conjectures.Goldbach.LinnikLogarithmicPrivateSupport : (by
  classical
  exact
    let privatePart := fun u J k : ℕ =>
      let m := u-2^k
      (m.primeFactors.filter fun p => Odd (m.factorization p) ∧
        ∀ i ∈ Finset.Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i)).prod id
    let len := fun (δ : ℝ) (x : ℕ) => ⌊δ^2 * Real.log (x : ℝ) / (8 * Real.log 2)⌋₊
    let good := fun (δ : ℝ) (x u : ℕ) =>
      ((1-δ)*(len δ x : ℝ) ≤
        (((Finset.Icc 1 (len δ x)).filter fun k =>
           (x : ℝ)^(1-δ) ≤ (privatePart u (len δ x) k : ℝ)).card : ℝ))
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ U : ℕ, ∀ u ≥ U, Odd u →
      (rad u : ℝ) ≤ (u : ℝ)^(δ/16) → good δ u u) := by
  intro privatePart len good rad habc δ hd hd1
  exact LPS.result habc hd hd1
