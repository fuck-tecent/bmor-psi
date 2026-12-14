import Mathlib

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

theorem LT.groupBound : (by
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

namespace LT
open Finset
def oddSet (m : ℕ) := m.primeFactors.filter fun p => Odd (m.factorization p)
def own (u J k : ℕ) :=
  (u-2^k).primeFactors.filter fun p =>
    Odd ((u-2^k).factorization p) ∧ ∀ i ∈ Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i)
def loss (u J k : ℕ) := (oddSet (u-2^k) \ own u J k).prod id
noncomputable def len (δ : ℝ) (x : ℕ) := ⌊δ^2 * Real.log (x : ℝ) / (8 * Real.log 2)⌋₊
end LT

namespace LT
open Finset

lemma square_part {u J k : ℕ} (hu : 2^J < u) (hk : k ∈ Icc 1 J) :
    ∃ d : ℕ, 0 < d ∧ u-2^k = d^2 * (loss u J k * (own u J k).prod id) := by
  let m := u - 2^k
  have hm : 0 < m := Nat.sub_pos_of_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp hk).2).trans_lt hu)
  have hs : own u J k ⊆ oddSet m := by
    intro p hp
    obtain ⟨h, hodd, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h, hodd⟩
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_, ?_⟩
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [loss, prod_sdiff hs]
    refine (Nat.prod_primeFactors_pow_factorization hm.ne').trans ?_
    rw [← Finset.prod_pow, oddSet, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    simp only [id_eq, ← pow_mul]
    split_ifs with h
    · rw [← pow_succ]
      rw [Nat.odd_iff] at h
      exact congrArg (fun n : ℕ => p ^ n) (by omega)
    · rw [mul_one]
      rw [Nat.odd_iff] at h
      exact congrArg (fun n : ℕ => p ^ n) (by omega)

end LT

namespace LT
open Finset

lemma eventually_scale {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, 1 < X ∧ 1 ≤ len δ X ∧
      2 * 2 ^ (len δ X) ≤ X ∧ 2 ≤ (X:ℝ) ^ (δ/4) / 2 ∧
      (len δ X:ℝ) * (8 * Real.log 2) ≤ δ^2 * Real.log X := by
  have ht : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
    ht.eventually (Filter.eventually_ge_atTop (8 * Real.log 2 / δ^2)),
    ht.eventually (Filter.eventually_ge_atTop (Real.log 4 / (δ / 4)))] with X hX h₁ h₂
  have hx : 1 < X := by omega
  have hx' : 1 < (X : ℝ) := by exact_mod_cast hx
  have hxp : 0 < (X : ℝ) := by linarith
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos hx'
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 8 * Real.log 2 := by positivity
  have hJ : 1 ≤ len δ X := by
    unfold len
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hden, one_mul, mul_comm (δ^2)]
    exact (div_le_iff₀ (by positivity : 0 < δ^2)).mp h₁
  have hfloor : (len δ X : ℝ) * (8 * Real.log 2) ≤ δ^2 * Real.log X := by
    apply (le_div_iff₀ hden).mp
    exact Nat.floor_le (by positivity)
  refine ⟨hx, hJ, ?_, ?_, hfloor⟩
  · have hJ' : 1 ≤ (len δ X : ℝ) := by exact_mod_cast hJ
    have hs : δ^2 ≤ 1 := by nlinarith
    have hu := hfloor.trans (mul_le_of_le_one_left hl.le hs)
    have hp : (2 : ℝ) * 2 ^ (len δ X) ≤ (X : ℝ) := by
      apply (Real.log_le_log_iff (by positivity) hxp).mp
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      nlinarith [mul_le_mul_of_nonneg_right hJ' hl₂.le]
    exact_mod_cast hp
  · have hp : (4 : ℝ) ≤ (X : ℝ) ^ (δ / 4) := by
      apply (Real.log_le_log_iff (by norm_num) (by positivity)).mp
      rw [Real.log_rpow hxp, mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < δ / 4)).mp h₂
    linarith

end LT

namespace LT
open Finset

def shared : Prop := (by
  classical
  exact
    ∀ u J : ℕ, Odd u → 1 ≤ J → 2^J < u →
      let I := Finset.Icc 1 J
      let D := fun k : ℕ => ((u-2^k).primeFactors.filter fun p =>
        ∃ i ∈ I, i ≠ k ∧ p ∣ (u-2^i)).prod id
      (∏ k ∈ I, D k) ≤ 2^(∑ d ∈ Finset.Ico 1 J, (J+d)))

lemma loss_prod (hs : shared) {u J : ℕ} (hu : 2^J < u) (ho : Odd u) (hj : 1 ≤ J) :
    (∏ k ∈ Finset.Icc 1 J, loss u J k) ≤ 2^(2*J^2) := by
  let S (k : ℕ) := (u-2^k).primeFactors.filter fun p =>
    ∃ i ∈ Icc 1 J, i ≠ k ∧ p ∣ (u-2^i)
  have hD : (∏ k ∈ Icc 1 J, (S k).prod id) ≤ 2^(∑ d ∈ Ico 1 J, (J+d)) :=
    hs u J ho hj hu
  calc
    _ ≤ ∏ k ∈ Icc 1 J, (S k).prod id := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun k _ => ?_
      unfold loss
      refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun _ _ => Nat.zero_le _) ?_
      · intro p hp
        obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
        obtain ⟨hm,hd⟩ := mem_filter.mp hm
        refine mem_filter.mpr ⟨hm, ?_⟩
        by_contra hh
        exact hn (mem_filter.mpr ⟨hm,hd,fun i hi hi' hdiv => hh ⟨i,hi,hi',hdiv⟩⟩)
      · intro p hp _
        exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    _ ≤ 2^(∑ d ∈ Ico 1 J, (J+d)) := hD
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ ∑ _d ∈ Ico 1 J, 2*J := sum_le_sum fun d hd => by
          have := (mem_Ico.mp hd).2
          omega
        _ = (J-1)*(2*J) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]
        _ ≤ J*(2*J) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = 2*J^2 := by ring

lemma loss_count (hs : shared) {u J X : ℕ} {δ : ℝ} (hu : 2^J < u) (ho : Odd u)
    (hj : 1 ≤ J) (hx : 1 < X) (hδ : 0 < δ)
    (hlog : (J:ℝ) * (8 * Real.log 2) ≤ δ^2 * Real.log X) :
    (((Icc 1 J).filter fun k => (X:ℝ)^(δ/2) < (loss u J k:ℝ)).card : ℝ) ≤ δ / 2 * J := by
  let B := (Icc 1 J).filter fun k => (X:ℝ)^(δ/2) < (loss u J k:ℝ)
  have hX : 1 < (X:ℝ) := by exact_mod_cast hx
  have hXp : 0 < (X:ℝ) := by linarith
  have hpos (k : ℕ) : 0 < loss u J k := by
    unfold loss
    refine prod_pos fun p hp => ?_
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sdiff.mp hp).1).1).pos
  have hB : ((X:ℝ)^(δ/2))^B.card ≤ (2:ℝ)^(2*J^2) := by
    calc
      _ = ∏ _k ∈ B, (X:ℝ)^(δ/2) := (prod_const _).symm
      _ ≤ ∏ k ∈ B, (loss u J k:ℝ) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun _ hk => (mem_filter.mp hk).2.le
      _ ≤ ∏ k ∈ Icc 1 J, (loss u J k:ℝ) := by
        refine prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun _ _ => by positivity) ?_
        intro k _ _
        exact_mod_cast (show 1 ≤ loss u J k from hpos k)
      _ ≤ (2:ℝ)^(2*J^2) := by exact_mod_cast loss_prod hs hu ho hj
  have h := Real.log_le_log (by positivity) hB
  rw [Real.log_pow, Real.log_rpow hXp, Real.log_pow] at h
  push_cast at h
  apply le_of_mul_le_mul_right _ (mul_pos (half_pos hδ) (Real.log_pos hX))
  change (B.card:ℝ) * (δ / 2 * Real.log X) ≤ _
  exact h.trans (by
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (J:ℝ) / 4 by positivity)
    linarith only [hm])

end LT

namespace LT
open Finset

lemma square_count (X b : ℕ) (hb : b ≤ X) (Y : ℝ) (hy : 2 ≤ Y) :
    (((Ioc X (2*X)).filter (fun u => ∃ d : ℕ, d ∈ Icc 1 (2*X) ∧ Y ≤ (d:ℝ) ∧ d^2 ∣ u-b)).card : ℝ) ≤ 20 * X / Y := by
  let k := ⌊Y / 2⌋₊
  let D := Ioo k (2 * X + 1)
  let F := fun d : ℕ => (Ioc 0 (2 * X / d ^ 2)).image (fun q => b + d ^ 2 * q)
  have hsub : ((Ioc X (2*X)).filter (fun u => ∃ d : ℕ, d ∈ Icc 1 (2*X) ∧
      Y ≤ (d:ℝ) ∧ d^2 ∣ u-b)) ⊆ D.biUnion F := by
    intro u hu
    obtain ⟨hu, d, hd, hyd, q, hq⟩ := mem_filter.mp hu
    obtain ⟨hxu, hux⟩ := mem_Ioc.mp hu
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
    have hkd : k < d := by
      have hk : (k : ℝ) ≤ Y / 2 := Nat.floor_le (by linarith)
      exact_mod_cast (show (k : ℝ) < (d : ℝ) by linarith)
    refine mem_biUnion.mpr ⟨d, mem_Ioo.mpr ⟨hkd, by omega⟩, ?_⟩
    refine mem_image.mpr ⟨q, mem_Ioc.mpr ⟨?_, ?_⟩, by omega⟩
    · by_contra! h
      rw [show q = 0 by omega, mul_zero] at hq
      omega
    · apply (Nat.le_div_iff_mul_le (by positivity : 0 < d ^ 2)).mpr
      rw [mul_comm, ← hq]
      omega
  have hf (d : ℕ) (hd : d ∈ D) : ((F d).card : ℝ) ≤ (2 * (X : ℝ)) * ((d : ℝ)^2)⁻¹ := by
    have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le k) (mem_Ioo.mp hd).1
    have hc : (F d).card ≤ 2 * X / d ^ 2 := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using
        (card_image_le (s := Ioc 0 (2 * X / d ^ 2)) (f := fun q => b + d ^ 2 * q))
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < (d : ℝ)^2)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < d ^ 2)).mp hc
  calc
    _ ≤ ((D.biUnion F).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ d ∈ D, ((F d).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast card_biUnion_le (s := D) (t := F)
    _ ≤ ∑ d ∈ D, 2 * (X : ℝ) * ((d : ℝ)^2)⁻¹ := sum_le_sum hf
    _ ≤ 2 * (X : ℝ) * (2 / ((k : ℝ) + 1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le k (2 * X + 1)) (by positivity)
    _ ≤ 20 * X / Y := by
      have hk : Y / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hY : 0 < Y := by linarith
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hY]
      nlinarith [mul_le_mul_of_nonneg_left (show 4 * Y ≤ 20 * ((k : ℝ) + 1) by linarith)
        (Nat.cast_nonneg (α := ℝ) X)]

end LT

namespace LT
open scoped Classical
open Finset

def Good (δ : ℝ) (X u J : ℕ) : Prop :=
  (1-δ)*(J : ℝ) ≤
    (((Icc 1 J).filter fun k => (X : ℝ)^(1-δ) ≤ (((own u J k).prod id : ℕ) : ℝ)).card : ℝ)

def Big (X : ℕ) (Y : ℝ) (u k : ℕ) : Prop :=
  ∃ d : ℕ, d ∈ Icc 1 (2*X) ∧ Y ≤ (d : ℝ) ∧ d^2 ∣ u-2^k

lemma threshold {x a b d δ : ℝ}
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : x ≤ 2 * (d^2 * (a*b))) (hl : a ≤ x^(δ/2)) (hp : b ≤ x^(1-δ)) :
    x^(δ/4)/2 ≤ d := by
  by_contra! hh
  have he : (x^(δ/4))^2 * (x^(δ/2) * x^(1-δ)) = x := by
    rw [sq, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx,
        show δ/4+δ/4+(δ/2+(1-δ)) = 1 by ring, Real.rpow_one]
  have ht : x ≤ 2 * ((x^(δ/4)/2)^2 * (x^(δ/2) * x^(1-δ))) := by
    apply h.trans
    gcongr
  linarith

lemma density {δ : ℝ} {X J u : ℕ} {Y : ℝ} (hbad : ¬ Good δ X u J)
    (hl : (((Icc 1 J).filter fun k => (X:ℝ)^(δ/2) < (loss u J k:ℝ)).card : ℝ) ≤ δ/2 * J)
    (hc : ∀ k ∈ Icc 1 J, (loss u J k:ℝ) ≤ (X:ℝ)^(δ/2) →
      (((own u J k).prod id : ℕ) : ℝ) < (X:ℝ)^(1-δ) → Big X Y u k) :
    δ/2 * J ≤ ∑ k ∈ Icc 1 J, if Big X Y u k then (1:ℝ) else 0 := by
  classical
  let I := Icc 1 J
  let A := I.filter fun k => (X:ℝ)^(1-δ) ≤ (((own u J k).prod id : ℕ) : ℝ)
  let B := I.filter fun k => (X:ℝ)^(δ/2) < (loss u J k:ℝ)
  let C := I.filter (Big X Y u)
  have hs : I ⊆ A ∪ (B ∪ C) := by
    intro k hk
    by_cases hp : (X:ℝ)^(1-δ) ≤ (((own u J k).prod id : ℕ) : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,hp⟩)
    apply mem_union_right
    by_cases ht : (X:ℝ)^(δ/2) < (loss u J k:ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hk,hc k hk (not_lt.mp ht) (not_le.mp hp)⟩)
  have hi : I.card = J := by simp [I, Nat.card_Icc]
  have hsum : (J:ℝ) ≤ (A.card : ℝ) + (B.card + (C.card : ℝ)) := by
    have hnat := (card_le_card hs).trans ((card_union_le A (B ∪ C)).trans
      (Nat.add_le_add_left (card_union_le B C) _))
    rw [hi] at hnat
    exact_mod_cast hnat
  change ¬ (1-δ)*(J:ℝ) ≤ (A.card:ℝ) at hbad
  change (B.card:ℝ) ≤ _ at hl
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change δ/2 * J ≤ (C.card:ℝ)
  linarith

lemma average {δ Y : ℝ} {X J : ℕ} (hd : 0 < δ) (hj : 1 ≤ J)
    (S : Finset ℕ) (hs : S ⊆ Ioc X (2*X))
    (hl : ∀ u ∈ S, δ/2 * J ≤ ∑ k ∈ Icc 1 J, if Big X Y u k then (1:ℝ) else 0)
    (hc : ∀ k ∈ Icc 1 J,
      (((Ioc X (2*X)).filter fun u => Big X Y u k).card : ℝ) ≤ 20 * X / Y) :
    (S.card:ℝ) ≤ (20 * X / Y) * 2 / δ := by
  classical
  have hav : (S.card:ℝ) * (δ/2 * J) ≤ (J:ℝ) * (20 * X / Y) := by
    calc
      _ = ∑ _u ∈ S, δ/2 * (J:ℝ) := by simp
      _ ≤ ∑ u ∈ S, ∑ k ∈ Icc 1 J, if Big X Y u k then (1:ℝ) else 0 := sum_le_sum hl
      _ = ∑ k ∈ Icc 1 J, ∑ u ∈ S, if Big X Y u k then (1:ℝ) else 0 := sum_comm
      _ ≤ ∑ _k ∈ Icc 1 J, 20 * (X:ℝ) / Y := by
        refine sum_le_sum fun k hk => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) (hc k hk)
      _ = _ := by simp [Nat.card_Icc]
  have hj' : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  apply (le_div_iff₀ hd).mpr
  apply le_of_mul_le_mul_right _ hj'
  linarith only [hav]
end LT

namespace LT
open Finset
open scoped Classical

set_option maxHeartbeats 800000 in
lemma main (hs : shared) (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Ioc X (2*X)).filter fun u => Odd u ∧ ¬ Good δ X u (len δ X)).card : ℝ) ≤
        C * (X : ℝ)^(1-δ/4) := by
  obtain ⟨X₀, hh⟩ := eventually_scale hδ hd
  refine ⟨80 / δ, by positivity, X₀, ?_⟩
  intro X hX
  obtain ⟨hx, hj, hpow, hy, hlog⟩ := hh X hX
  let J := len δ X
  let Y := (X:ℝ)^(δ/4) / 2
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have ht (k : ℕ) (hk : k ∈ Icc 1 J) : 2 * 2^k ≤ X :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (mem_Icc.mp hk).2)).trans hpow
  have heq : 20 * (X:ℝ) / Y * 2 / δ = 80 / δ * (X:ℝ)^(1-δ/4) := by
    rw [Real.rpow_sub hx', Real.rpow_one]
    unfold Y
    have hx0 : 0 < (X:ℝ)^(δ/4) := by positivity
    field_simp
    <;> ring
  rw [← heq]
  refine average hδ hj _ (filter_subset _ _) ?_ ?_
  · intro u hu
    obtain ⟨hi, ho, hb⟩ := mem_filter.mp hu
    obtain ⟨hxu, hux⟩ := mem_Ioc.mp hi
    have hJ : 2^J < u := by change 2 * 2^J ≤ X at hpow; omega
    refine density hb (loss_count hs hJ ho hj hx hδ hlog) ?_
    intro k hk hl hp
    have htx := ht k hk
    obtain ⟨d, hdp, he⟩ := square_part hJ hk
    have hdiv : d^2 ∣ u-2^k := ⟨_, he⟩
    have hdle := Nat.le_of_dvd (show 0 < u-2^k by omega)
      (dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) hdiv)
    refine ⟨d, mem_Icc.mpr ⟨hdp, by omega⟩, ?_, hdiv⟩
    apply threshold hx' (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ hl hp.le
    have hnat : X ≤ 2 * (d^2 * (loss u J k * (own u J k).prod id)) := by rw [← he]; omega
    exact_mod_cast hnat
  · intro k hk
    have := ht k hk
    apply le_trans _ (square_count X (2^k) (by omega) Y hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    obtain ⟨hu, hd⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu, hd⟩

end LT

theorem Conjectures.Goldbach.LinnikTypicalPrivateSupport : (by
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
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Finset.Ioc X (2*X)).filter fun u => Odd u ∧ ¬ good δ X u).card : ℝ) ≤
        C * (X : ℝ)^(1-δ/4)) := by
  classical
  exact LT.main LT.groupBound
