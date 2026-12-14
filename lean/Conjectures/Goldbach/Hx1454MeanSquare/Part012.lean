import Conjectures.Goldbach.Hx1454MeanSquare.Part010
import Conjectures.Goldbach.Hx1454MeanSquare.Part011
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.ProductLength -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {s : Shape (4*X) j}

private theorem support_sum (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hj : j ∈ Icc 1 40) {B : ℝ}
    (hf : ∀ n ≤ 4*X, |piece (4*X) j s n| ≤ B) :
    (∑ k ∈ range (4*X), ‖(piece (4*X) j s k:ℂ)*weights ψ X k‖^2) ≤
      (2:ℝ)^80 * (length s:ℝ) * B^2 := by
  let L := 2^80 * length s
  let S := (range (4*X)).filter (fun k => k < L)
  have hs : S ⊆ range L := fun _ hk => mem_range.mpr (mem_filter.mp hk).2
  have hc : (S.card:ℝ) ≤ (2:ℝ)^80 * (length s:ℝ) := by
    have hi := card_le_card hs
    rw [card_range] at hi
    unfold L at hi
    exact_mod_cast hi
  have hz (k : ℕ) (hk : k ∈ range (4*X)) (he : k ∉ S) :
      ‖(piece (4*X) j s k:ℂ)*weights ψ X k‖^2 = 0 := by
    have hh : piece (4*X) j s k = 0 := by
      by_contra hn
      have h := mem_Icc.mp hj
      apply he
      apply mem_filter.mpr
      refine ⟨hk, (piece_support h.1 hn).2.trans_le ?_⟩
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hh]
  rw [← sum_subset (show S ⊆ range (4*X) from filter_subset _ _) hz]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg B))
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro k hk
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (weight_norm hψ hm X k)).trans
    (hf k (mem_range.mp (mem_filter.mp hk).1).le)

theorem length_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : Block ψ X δ t J V P) (hn : J.Nonempty)
    (hj : j ∈ Icc 1 40) (hs : Large ψ X t J V j s) {B : ℝ}
    (hf : ∀ n ≤ 4*X, |piece (4*X) j s n| ≤ B) :
    (J.card:ℝ) * V^2 ≤ loss (4*X)^2 * (4*(X:ℝ)) * ((2:ℝ)^80 * (length s:ℝ) * B^2) := by
  have hc : 0 < (J.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc, ← sq, ← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg hc.le hb.2.1.le) hs 2).trans
  rw [mul_pow]
  have hp := (pairing_energy hx hb (piece (4*X) j s)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (support_sum hψ hm hj hf)
      (by positivity)) hc.le)
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg (loss (4*X)))).trans_eq
  ring

theorem depth_bound {d : ℝ} (hd : 0 < d) {Y : ℕ} (hy : 0 < Y) :
    (depth Y:ℝ) ≤ (1 + 1/d / Real.log 2) * (Y:ℝ)^d := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : (2:ℝ)^(Nat.log 2 Y) ≤ (Y:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hy.ne'
  have hh := (Real.log_le_log (by positivity) hr).trans (Real.log_le_rpow_div (by positivity) hd)
  rw [Real.log_pow] at hh
  have h1 : (1:ℝ) ≤ (Y:ℝ)^d :=
    Real.one_le_rpow (by exact_mod_cast hy) hd.le
  unfold depth
  push_cast
  apply le_trans (add_le_add ((le_div_iff₀ h2).mpr hh) h1)
  exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
theorem loss_bound {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ Y : ℕ, 0 < Y → loss Y ≤ A * (Y:ℝ)^η := by
  let d := η/80
  have hd : 0 < d := by unfold d; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨total*(1+1/d / Real.log 2)^80,mul_pos total_pos (by positivity),?_⟩
  intro Y hy
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (depth_bound hd hy) 80) total_pos.le).trans_eq
  rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [show d * ↑(80:ℕ) = η by unfold d; push_cast; ring]

set_option maxRecDepth 4096 in
private theorem coefficient_budget (hδ : 0 < δ) (C : ℝ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      loss (4*X)^2 * 4 * (2:ℝ)^80 * (C * (↑(4*X:ℕ):ℝ)^(δ/16))^2 ≤ (X:ℝ)^(δ/2) := by
  let d := δ/16
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨A,hA,ha⟩ := loss_bound hd
  let D := (A * 4^d)^2 * 4 * (2:ℝ)^80 * (C * 4^d)^2
  have hp := (tendsto_rpow_atTop (show 0 < δ/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.eventually (eventually_ge_atTop D))
  refine ⟨max 1 N,?_⟩
  intro X hX
  have hx : 0 < X := by omega
  have hy : 0 < (X:ℝ) := by positivity
  have ht : D ≤ (X:ℝ)^(δ/4) := hN X (by omega)
  have hl := pow_le_pow_left₀ (loss_pos (4*X)).le (ha (4*X) (by omega)) 2
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : (0:ℝ) ≤ 2^80)) (sq_nonneg _)).trans
  calc
    _ = D * ((X:ℝ)^d)^4 := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hy.le]
      unfold D d
      ring
    _ ≤ (X:ℝ)^(δ/4) * ((X:ℝ)^d)^4 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hy.le,← Real.rpow_add hy]
      congr 1
      unfold d
      push_cast
      ring

theorem energy_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∀ δ t J V P, Block ψ X δ t J V P → J.Nonempty →
      ∀ j ∈ Icc 1 40, ∀ s : Shape (4*X) j, Large ψ X t J V j s →
        (J.card:ℝ) * V^2 ≤ (X:ℝ) * (length s:ℝ) * (X:ℝ)^(η/2) := by
  obtain ⟨C,_,hc⟩ := coefficient_bound (show 0 < η/16 by positivity)
  obtain ⟨N,hN⟩ := coefficient_budget hη C
  refine ⟨max 1 N,?_⟩
  intro X hx δ t J V P hb hn j hj s hs
  apply (length_energy hψ hm (by omega) hb hn hj hs (hc _ _ s hj)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hN X (by omega)) (by positivity))
  exact le_of_eq (by ring)

end HXMS19.Boxes
end

/- Goldbach19.ProductCount -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure ProductBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop where
  block : Block ψ X δ t J V P
  critical : Critical X δ t J V P
  energy : (J.card:ℝ) * V^2 ≤ (4*(X:ℝ))^2 * Real.log (4*(X:ℝ))^2
  order : j ∈ Icc 1 40
  large : Large ψ X t J V j s
  upper : length s < 4*X
  restricted : ∀ i : Fin j, ((2^(s.1 i).val : ℕ) : ℝ) ≤ (⌊Real.sqrt (4*X:ℕ)⌋₊:ℝ)^(1/16:ℝ)
  mass : (J.card:ℝ) * V^2 ≤ (X:ℝ) * (length s:ℝ) * (X:ℝ)^(δ/2)
  coupled : (X:ℝ)^(19/8+δ/2) < (length s:ℝ) * V^2
  long : (X:ℝ)^(7/8+δ/4) < (length s:ℝ)

def ProductCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P j (s : Shape (4*X) j), ProductBlock ψ X δ t J V P j s →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

variable {ψ : ℝ → ℝ} {δ : ℝ}

theorem forced_length {x V M L : ℝ} (hx : 0 < x)
    (hv : V^2 ≤ x^(3/2+δ/4)) (hl : 0 ≤ L)
    (h : x * x^(19/8+δ) < M * V^4) (he : M * V^2 ≤ x * L * x^(δ/2)) :
    x^(19/8+δ/2) < L * V^2 ∧ x^(7/8+δ/4) < L := by
  have hc : x^(19/8+δ/2) < L * V^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ x * x^(δ/2) by positivity)
    rw [mul_assoc x,← Real.rpow_add hx,show δ/2+(19/8+δ/2) = 19/8+δ by ring]
    apply h.trans_le
    rw [show M * V^4 = M * V^2 * V^2 by ring]
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  refine ⟨hc,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ x^(3/2+δ/4) by positivity)
  rw [← Real.rpow_add hx,show 7/8+δ/4+(3/2+δ/4) = 19/8+δ/2 by ring]
  exact hc.trans_le (mul_le_mul_of_nonneg_left hv hl)

theorem products_of_excess (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P, Block ψ X δ t J V P →
      Critical X δ t J V P → (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4 →
      ∃ j, ∃ s : Shape (4*X) j, ProductBlock ψ X δ t J V P j s := by
  obtain ⟨N,hN⟩ := energy_eventually hψ hm hδ
  refine ⟨max 4 N,?_⟩
  intro X hx t J V P hb hc he
  have hX : 0 < X := by omega
  have hn : J.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_trans (by positivity) hc.2.1))
  obtain ⟨j,hj,s,hs,hu,hr⟩ := selected hψ (by omega) hb hn
  have h := hN X (by omega) δ t J V P hb hn j hj s hs
  obtain ⟨h1,h2⟩ := forced_length (by positivity) hc.2.2.2.1 (Nat.cast_nonneg _) he h
  exact ⟨j,s,hb,hc,block_energy hψ hm hX hb,hj,hs,hu,hr,h,h1,h2⟩

theorem critical_of_products (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hδ : 0 < δ) (hpr : ProductCount ψ δ) : CriticalCount ψ δ := by
  obtain ⟨N,hN⟩ := products_of_excess hψ hm hδ
  obtain ⟨K,hK,M,hM⟩ := hpr
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),max N M,?_⟩
  intro X hx t J V P hb hc
  rcases le_or_gt ((J.card:ℝ) * V^4) ((X:ℝ) * (X:ℝ)^(19/8+δ)) with hle|he
  · apply hle.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show (X:ℝ) ≤ 4*X by linarith [Nat.cast_nonneg (α := ℝ) X]).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  obtain ⟨j,s,h⟩ := hN X (by omega) t J V P hb hc he
  apply (hM X (by omega) t J V P j s h).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

theorem critical_iff_products (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hδ : 0 < δ) : CriticalCount ψ δ ↔ ProductCount ψ δ := by
  refine ⟨?_,critical_of_products hψ hm hδ⟩
  rintro ⟨K,hK,N,hN⟩
  exact ⟨K,hK,N,fun X hx t J V P _ _ h => hN X hx t J V P h.block h.critical⟩

end HXMS19.Boxes
end

/- Goldbach19.Multipliers -/
section
namespace HXMS19.Multiplier

open ArcChoice HXMS19.Additive AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem spaced_card {ι : Type*} [LinearOrder ι] (T : Finset ι) (y : ι → ℝ)
    {u v d : ℝ} (huv : u ≤ v + d) (hy : ∀ i ∈ T, u ≤ y i ∧ y i ≤ v)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, j < i → d ≤ y i - y j) :
    (T.card : ℝ) * d ≤ v - u + d := by
  induction T using Finset.induction_on_max generalizing v with
  | empty =>
    rw [card_empty, Nat.cast_zero, zero_mul]
    linarith
  | insert i T hlt ih =>
    have hi := hy i (mem_insert_self i T)
    have hrest : ∀ j ∈ T, u ≤ y j ∧ y j ≤ v - d := by
      intro j hj
      refine ⟨(hy j (mem_insert_of_mem hj)).1, ?_⟩
      linarith [hsep i (mem_insert_self i T) j (mem_insert_of_mem hj) (hlt j hj)]
    have h := ih (v := v - d) (by linarith) hrest fun m hm n hn =>
      hsep m (mem_insert_of_mem hm) n (mem_insert_of_mem hn)
    have hiT : i ∉ T := fun hmem => (hlt i hmem).false
    rw [card_insert_of_notMem hiT, Nat.cast_add, Nat.cast_one]
    linarith

theorem packing (S : Finset ℕ) (z a : ℕ → ℝ) {G B : ℝ} (hg : 0 < G) (hb : 0 ≤ B)
    (hz : ∀ m ∈ S, ∃ k : ℤ, z m = (k:ℝ))
    (h1 : ∀ m ∈ S, |z m| ≤ G)
    (h2 : ∀ m ∈ S, -B ≤ a m ∧ a m ≤ 2*B)
    (h3 : ∀ m ∈ S, ∀ n ∈ S, n < m → z m = z n → G ≤ a m - a n) :
    (S.card:ℝ) * G ≤ (2*G+1)*(G+3*B) := by
  have classes : ((S.image z).card : ℝ) ≤ 2*G+1 := by
    have bounds : ∀ x ∈ S.image z, -G ≤ x ∧ x ≤ G := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      exact abs_le.mp (h1 m hm)
    have gap : ∀ x ∈ S.image z, ∀ y ∈ S.image z, y < x → 1 ≤ x - y := by
      intro x hx y hy hlt
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      obtain ⟨k, hk⟩ := hz m hm
      obtain ⟨l, hl⟩ := hz n hn
      rw [hk, hl] at hlt ⊢
      have h : l < k := by exact_mod_cast hlt
      exact_mod_cast (show (1 : ℤ) ≤ k - l by omega)
    linarith [spaced_card (S.image z) (fun x => x) (u := -G) (v := G) (d := 1)
      (by linarith) bounds gap]
  have fibre (t : ℝ) : ((S.filter fun i => z i = t).card : ℝ) * G ≤ G+3*B := by
    have h := spaced_card (S.filter fun i => z i = t) a (u := -B) (v := 2*B) (d := G)
      (by linarith) (fun i hi => h2 i (mem_filter.mp hi).1) (by
        intro m hm n hn hlt
        obtain ⟨hms, hmt⟩ := mem_filter.mp hm
        obtain ⟨hns, hnt⟩ := mem_filter.mp hn
        exact h3 m hms n hns hlt (hmt.trans hnt.symm))
    linarith
  have split : S.card = ∑ t ∈ S.image z, (S.filter fun i => z i = t).card :=
    card_eq_sum_card_fiberwise (f := z) fun _ hi => mem_image_of_mem z hi
  rw [split, Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ _t ∈ S.image z, (G+3*B) := sum_le_sum fun t _ => fibre t
    _ = ((S.image z).card : ℝ) * (G+3*B) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right classes (by positivity)

theorem spacing (x : AddCircle (1:ℝ)) (S : Finset ℕ) (e : ℕ → ℝ) {M s : ℝ}
    (hm : 0 < M) (hs : 0 < s)
    (he : ∀ k : ℕ, (e k : AddCircle (1:ℝ)) = k • x)
    (hn : ∀ k : ℕ, |e k| = ‖k • x‖)
    (hS : ∀ k : ℕ, k ∈ S ↔ 0 < k ∧ (k:ℝ) ≤ M ∧ |e k| ≤ s)
    {q : ℕ} (hq : q ∈ S)
    (hmin : ∀ k ∈ S, (q:ℝ)*s + M*|e q| ≤ (k:ℝ)*s + M*|e k|)
    {m n : ℕ} (hlt : n < m) (hz : (q:ℝ)*e m - m*e q = (q:ℝ)*e n - n*e q) :
    q ≤ m-n := by
  by_contra! hsmall
  obtain ⟨hqpos, hqM, hqs⟩ := (hS q).mp hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have hd : ((m - n : ℕ) : ℝ) < q := by exact_mod_cast hsmall
  have hdet : (q : ℝ) * (e m - e n) = ((m - n : ℕ) : ℝ) * e q := by
    rw [Nat.cast_sub hlt.le]
    linarith only [hz]
  have hdiff : |e m - e n| ≤ |e q| := by
    apply (mul_le_mul_iff_right₀ hqR).mp
    have ha := congrArg abs hdet
    have hd0 : 0 ≤ ((m - n : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_mul, abs_of_pos hqR, abs_of_nonneg hd0] at ha
    exact ha.trans_le (mul_le_mul_of_nonneg_right hd.le (abs_nonneg _))
  
  have hgap : |e (m - n)| ≤ |e q| := calc
    |e (m - n)| = ‖((e m - e n : ℝ) : AddCircle (1 : ℝ))‖ := by
      rw [hn, sub_nsmul x hlt.le, ← sub_eq_add_neg, AddCircle.coe_sub, he, he]
    _ ≤ ‖e m - e n‖ := QuotientAddGroup.norm_mk_le_norm
    _ = |e m - e n| := Real.norm_eq_abs _
    _ ≤ |e q| := hdiff
  have hdS : m - n ∈ S :=
    (hS _).mpr ⟨Nat.sub_pos_of_lt hlt, hd.le.trans hqM, hgap.trans hqs⟩
  exact (hmin _ hdS).not_gt (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_right hd hs) (mul_le_mul_of_nonneg_left hgap hm.le))

theorem integer_det (x : AddCircle (1:ℝ)) (q m : ℕ) :
    ∃ k : ℤ, (q:ℝ)*offset (m • x) - m*offset (q • x) = (k:ℝ) := by
  have h : (((q:ℝ)*offset (m • x) - m*offset (q • x) : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, AddCircle.coe_nsmul,
      AddCircle.coe_nsmul, offset_coe, offset_coe, smul_comm, sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  exact ⟨k,by simpa using hk.symm⟩

theorem signed_sep {q m n : ℕ} {s M a b w : ℝ} (hq : 0 < q)
    (hm : 0 < M) (hs : 0 < s) (hd : q ≤ m-n)
    (hz : (q:ℝ)*a - m*w = (q:ℝ)*b - n*w) :
    (q:ℝ)*s + M*|w| ≤ (m*s + (if 0 ≤ w then M*a else -(M*a))) -
      (n*s + (if 0 ≤ w then M*b else -(M*b))) := by
  have hq' : 0 < (q:ℝ) := by positivity
  have h : (q:ℝ) ≤ (m:ℝ)-n := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show q+n ≤ m by omega)
  have ha := mul_le_mul_of_nonneg_right h hs.le
  split
  next hw =>
    rw [abs_of_nonneg hw]
    have hh : w ≤ a - b := by
      apply le_of_mul_le_mul_left _ hq'
      linarith only [hz,mul_le_mul_of_nonneg_right h hw]
    linarith only [ha,mul_le_mul_of_nonneg_left hh hm.le]
  next hw =>
    have hw' := le_of_not_ge hw
    rw [abs_of_nonpos hw']
    have hh : a - b ≤ w := by
      apply le_of_mul_le_mul_left _ hq'
      linarith only [hz,mul_le_mul_of_nonpos_right h hw']
    linarith only [ha,mul_le_mul_of_nonneg_left hh hm.le]

theorem count_arithmetic {M Y s H q d N : ℝ} (hm : 0 < M) (hs : 0 < s)
    (hy : 0 ≤ Y) (hh : 0 < H) (hq : 0 < q) (hq' : q ≤ M) (hd : 0 ≤ d)
    (hd' : d ≤ s) (hh' : H ≤ q + Y*d)
    (hc : N * (q*s+M*d) ≤ (2*(q*s+M*d)+1)*(q*s+M*d+3*(M*s))) :
    N ≤ 10*M*s+4*(M+Y*s)/H := by
  let G := q*s + M*d
  have hg : 0 < G := by unfold G; positivity
  have hu : G ≤ 2*(M*s) := by
    unfold G
    linarith only [mul_le_mul_of_nonneg_right hq' hs.le,mul_le_mul_of_nonneg_left hd' hm.le]
  have h1 : H ≤ M+Y*s := hh'.trans (add_le_add hq' (mul_le_mul_of_nonneg_left hd' hy))
  have h2 : M*s*H ≤ (M+Y*s)*G := by
    apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ M*s)).trans
    unfold G
    nlinarith only [show 0 ≤ M*M*d by positivity, show 0 ≤ Y*s*q*s by positivity]
  have h3 : N*G ≤ 10*M*s*G + (G+3*M*s) := by
    change N*G ≤ (2*G+1)*(G+3*(M*s)) at hc
    nlinarith only [hc,mul_le_mul_of_nonneg_right hu hg.le]
  apply le_of_mul_le_mul_right _ hg
  rw [add_mul,div_mul_eq_mul_div]
  apply h3.trans
  exact add_le_add_right ((le_div_iff₀ hh).mpr (by
    linarith only [h2,mul_le_mul_of_nonneg_right h1 hg.le])) _

noncomputable def hits (x : AddCircle (1:ℝ)) (M s : ℝ) : Finset ℕ :=
  (Icc 1 ⌊M⌋₊).filter (fun k => ‖k • x‖ ≤ s)

theorem mem_hits {x : AddCircle (1:ℝ)} {M s : ℝ} (hm : 0 < M) (k : ℕ) :
    k ∈ hits x M s ↔ 0 < k ∧ (k:ℝ) ≤ M ∧ ‖k • x‖ ≤ s := by
  rw [hits,mem_filter,mem_Icc,Nat.le_floor_iff hm.le,and_assoc]
  rfl

theorem count_hits (x : AddCircle (1:ℝ)) {M s Y H : ℝ} (hm : 0 < M) (hs : 0 < s)
    (hy : 0 ≤ Y) (hh : 0 < H)
    (hl : ∀ k ∈ hits x M s, H ≤ (k:ℝ) + Y * ‖k • x‖) :
    ((hits x M s).card:ℝ) ≤ 10*M*s + 4*(M+Y*s)/H := by
  let S := hits x M s
  let e (m : ℕ) := offset (m • x)
  have he (k : ℕ) : (e k : AddCircle (1:ℝ)) = k • x := offset_coe _
  have hn (k : ℕ) : |e k| = ‖k • x‖ := offset_norm _
  have hS (k : ℕ) : k ∈ S ↔ 0 < k ∧ (k:ℝ) ≤ M ∧ |e k| ≤ s := by
    rw [hn]
    exact mem_hits hm k
  by_cases h : S.Nonempty
  · obtain ⟨q,hq,hmin⟩ := exists_min_image S (fun m => (m:ℝ)*s + M*|e m|) h
    obtain ⟨h0,h1,h2⟩ := (hS q).mp hq
    let z (m : ℕ) := (q:ℝ)*e m - m*e q
    let a (m : ℕ) := (m:ℝ)*s + (if 0 ≤ e q then M*e m else -(M*e m))
    have h0' : 0 < (q:ℝ) := by positivity
    have hlow := hl q hq
    rw [← hn] at hlow
    apply count_arithmetic hm hs hy hh h0' h1 (abs_nonneg (e q)) h2 hlow
    apply packing S z a (by positivity) (by positivity)
    · exact fun m _ => integer_det x q m
    · intro m hmem
      obtain ⟨_,hm1,hm2⟩ := (hS m).mp hmem
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos h0',abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
      exact add_le_add (mul_le_mul_of_nonneg_left hm2 h0'.le)
        (mul_le_mul_of_nonneg_right hm1 (abs_nonneg _))
    · intro m hmem
      obtain ⟨_,hm1,hm2⟩ := (hS m).mp hmem
      have hu := mul_le_mul_of_nonneg_right hm1 hs.le
      have hv := mul_le_mul_of_nonneg_left (abs_le.mp hm2).1 hm.le
      have hw := mul_le_mul_of_nonneg_left (abs_le.mp hm2).2 hm.le
      have ht : 0 ≤ (m:ℝ)*s := by positivity
      unfold a
      split <;> constructor <;> linarith only [hu,hv,hw,ht]
    · intro m _ n _ hlt hz
      exact signed_sep h0 hm hs (spacing x S e hm hs he hn hS hq hmin hlt hz) hz
  · change (S.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

variable {X i : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ} {V P δ : ℝ}

theorem height_of_critical (hx : 0 < X) (hc : Critical X δ t J V P)
    (hi : i ∈ J) (q : ℕ) (hq : 0 < q) (hq' : q ≤ 4*X) :
    V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ))) ≤
      (q:ℝ) + 4*(X:ℝ) * ‖q • (t + sample X i)‖ := by
  let s := ‖q • (t + sample X i)‖
  have h : i ∈ foldedSet X q t J s := mem_filter.mpr ⟨hi,le_rfl⟩
  have h1 : (1:ℝ) ≤ ((foldedSet X q t J s).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (foldedSet X q t J s).Nonempty from ⟨i,h⟩)
  apply (div_le_iff₀' (by positivity : 0 < (X:ℝ)^(δ/4)*(4*(X:ℝ)))).mpr
  exact (le_mul_of_one_le_left (sq_nonneg V) h1).trans
    (hc.2.2.2.2 q s hq hq' (norm_nonneg _))

theorem critical_multipliers (hx : 0 < X) (hv : 0 < V)
    (hc : Critical X δ t J V P) (hi : i ∈ J)
    {M s : ℝ} (hm : 0 < M) (hs : 0 < s) (hl : M ≤ 4*(X:ℝ)) :
    ((hits (t + sample X i) M s).card:ℝ) ≤
      10*M*s + 4*(M+4*(X:ℝ)*s) / (V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ)))) := by
  apply count_hits _ hm hs (by positivity) (by positivity)
  intro q hq
  obtain ⟨h0,h1,_⟩ := (mem_hits hm q).mp hq
  exact height_of_critical hx hc hi q h0 (by exact_mod_cast h1.trans hl)

end HXMS19.Multiplier
end

/- Goldbach19.CapSum -/
section
namespace HXMS19.Multiplier

open HXMS19.Additive ArcChoice ExtendedModel AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def cap (W : ℝ) (x : AddCircle (1:ℝ)) : ℝ :=
  if ‖x‖ ≤ 1/W then W else 1/‖x‖

theorem cap_nonneg {W : ℝ} (hw : 0 < W) (x : AddCircle (1:ℝ)) : 0 ≤ cap W x := by
  unfold cap
  split <;> positivity

theorem cap_le {W : ℝ} (hw : 0 < W) (x : AddCircle (1:ℝ)) : cap W x ≤ W := by
  unfold cap
  split
  · exact le_rfl
  next h =>
    have hx := (by positivity : 0 < 1/W).trans (lt_of_not_ge h)
    exact (div_le_iff₀' hx).mpr ((div_lt_iff₀ hw).mp (lt_of_not_ge h)).le

theorem cap_step {W : ℝ} (hw : 0 < W) (x : AddCircle (1:ℝ)) :
    cap (W*2) x ≤ cap W x + if ‖x‖ ≤ 1/W then W else 0 := by
  by_cases h : ‖x‖ ≤ 1/W
  · apply (cap_le (by positivity) x).trans
    rw [cap,ite_eq_left h,ite_eq_left h]
    exact le_of_eq (by ring)
  have hn : ¬ ‖x‖ ≤ 1/(W*2) := fun he =>
    h (he.trans (one_div_le_one_div_of_le hw (by linarith)))
  simp only [cap,ite_eq_right h,ite_eq_right hn,add_zero,le_refl]

theorem partial_sum {W l r : ℕ} (hw : 0 < W) (hl : W ≤ l)
    (hr : l ≤ r) (hu : r ≤ 2*W) (x : AddCircle (1:ℝ)) :
    ‖∑ k ∈ Ico l r, (fourier 1 x)^k‖ ≤ cap W x := by
  have hf : ‖fourier 1 x‖ = 1 := by rw [fourier_one, Circle.norm_coe]
  unfold cap
  split
  · apply (norm_sum_le _ _).trans
    simp only [norm_pow,hf,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
    exact_mod_cast (show r-l ≤ W by omega)
  next h =>
    have hx := (by positivity : 0 < 1/(W:ℝ)).trans (lt_of_not_ge h)
    have hd : 4*‖x‖ ≤ ‖fourier 1 x - 1‖ := by
      have hh : |offset x| ≤ 1/2 := coordinate_half _ _
      simpa only [offset_norm,offset_coe] using chord hh
    have ha : ‖∑ k ∈ Ico l r, (fourier 1 x)^k‖ * ‖fourier 1 x - 1‖ ≤ 2 := by
      rw [← norm_mul,geom_sum_Ico_mul _ hr]
      apply (norm_sub_le _ _).trans
      norm_num [norm_pow]
    apply (le_div_iff₀ hx).mpr
    linarith only [ha,mul_le_mul_of_nonneg_left hd
      (norm_nonneg (∑ k ∈ Ico l r, (fourier 1 x)^k))]

variable {X i : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ} {V P δ : ℝ}

theorem cap_sum (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P) (hi : i ∈ J)
    {N : ℕ} (hn : 0 < N) (hn' : N ≤ 4*X) {B : ℝ} (b : ℕ)
    (hb : (N:ℝ) * 2^b ≤ B) :
    (∑ m ∈ Icc 1 N, cap (2^b) (m • (t + sample X i))) ≤
      (b+1:ℝ) * (10*N + 4*(B+4*(X:ℝ)) / (V^2 / ((X:ℝ)^(δ/4)*(4*X)))) := by
  let x := t + sample X i
  let H := V^2 / ((X:ℝ)^(δ/4)*(4*X))
  let A := 10*(N:ℝ) + 4*(B+4*(X:ℝ))/H
  have hH : 0 < H := by unfold H; positivity
  have hB : 0 ≤ B := (by positivity : 0 ≤ (N:ℝ)*2^b).trans hb
  change (∑ m ∈ Icc 1 N, cap (2^b) (m • x)) ≤ (b+1:ℝ)*A
  induction b with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero]
    apply (sum_le_sum (s := Icc 1 N) (fun m _ => cap_le one_pos (m • x))).trans
    rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,show N+1-1=N by omega]
    unfold A
    linarith [show 0 ≤ 4*(B+4*(X:ℝ))/H by positivity]
  | succ b ih =>
    let W : ℝ := 2^b
    have hw : 0 < W := by unfold W; positivity
    have hb' : (N:ℝ)*W ≤ B := by
      rw [pow_succ] at hb
      unfold W
      linarith [show 0 ≤ (N:ℝ)*2^b by positivity]
    have hc' : ((hits x N (1/W)).card:ℝ) ≤
        10*N*(1/W) + 4*(N+4*(X:ℝ)*(1/W))/H :=
      critical_multipliers hx hv hc hi (by positivity) (by positivity) (by exact_mod_cast hn')
    have ha : ((hits x N (1/W)).card:ℝ) * W ≤ A := by
      apply (mul_le_mul_of_nonneg_right hc' hw.le).trans
      have he : (10*N*(1/W) + 4*(N+4*(X:ℝ)*(1/W))/H)*W =
          10*N + 4*((N:ℝ)*W+4*(X:ℝ))/H := by field_simp
      rw [he]
      unfold A
      gcongr
    have hs : (∑ m ∈ Icc 1 N, if ‖m • x‖ ≤ 1/W then W else 0) ≤ A := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      simpa only [hits,Nat.floor_natCast] using ha
    rw [pow_succ]
    apply (sum_le_sum (fun m _ => cap_step hw (m • x))).trans
    rw [sum_add_distrib]
    apply (add_le_add (ih hb') hs).trans_eq
    push_cast
    ring

end HXMS19.Multiplier
end

/- Goldbach19.FlatAbel -/
section
namespace HXMS19.Boxes

open AddCircle Finset

private theorem min_endpoint {w : ℕ → ℝ} (hw : Monotone w ∨ Antitone w)
    {l r n : ℕ} (hn : l + n.succ = r) :
    ∃ m l' r' : ℕ, m ∈ Ico l r ∧ l ≤ l' ∧ r' ≤ r ∧ l' + n = r' ∧
      (∀ k ∈ Ico l' r', w m ≤ w k) ∧
      ∀ k ∈ Ico l r, k ∉ Ico l' r' → k = m := by
  simp only [mem_Ico]
  rcases hw with hw | hw
  · refine ⟨l, l + 1, r, ⟨le_rfl, by omega⟩, by omega, le_rfl, by omega, ?_, ?_⟩
    · intro k hk
      exact hw (by omega)
    · intro k hk hk'
      omega
  · refine ⟨r - 1, l, r - 1, by omega, le_rfl, by omega, by omega, ?_, ?_⟩
    · intro k hk
      exact hw (by omega)
    · intro k hk hk'
      omega

private theorem abel_interval {L R : ℕ} (hLR : L ≤ R) (z : ℕ → ℂ) (w : ℕ → ℝ) {B D : ℝ}
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hw : Monotone w ∨ Antitone w)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k ∈ Ico L R, w k ≤ B)
    (hp : ∀ l r : ℕ, L ≤ l → l ≤ r → r ≤ R → ‖∑ k ∈ Ico l r, z k‖ ≤ D) :
    ‖∑ k ∈ Ico L R, (w k : ℂ) * z k‖ ≤ B * D := by
  have aux (n l r : ℕ) (hl : L ≤ l) (hr : r ≤ R) (hn : l + n = r)
      (c : ℝ) (hcB : c ≤ B) (hc : ∀ k ∈ Ico l r, c ≤ w k) :
      ‖∑ k ∈ Ico l r, ((w k - c : ℝ) : ℂ) * z k‖ ≤ (B - c) * D := by
    induction n generalizing l r c with
    | zero =>
      rw [Ico_eq_empty_of_le (show r ≤ l by omega), sum_empty, norm_zero]
      exact mul_nonneg (sub_nonneg.mpr hcB) hd
    | succ n ih =>
      have hlr : l < r := by omega
      obtain ⟨m, l', r', hm, hl', hr', hlen, hmin, hdrop⟩ := min_endpoint hw hn
      have hcm := sub_nonneg.mpr (hc m hm)
      have hmB := hw1 m (Ico_subset_Ico hl hr hm)
      have hrest := ih l' r' (hl.trans hl') (hr'.trans hr) hlen (w m) hmB hmin
      have heq : (∑ k ∈ Ico l r, ((w k - c : ℝ) : ℂ) * z k) =
          ((w m - c : ℝ) : ℂ) * (∑ k ∈ Ico l r, z k) +
          ∑ k ∈ Ico l' r', ((w k - w m : ℝ) : ℂ) * z k := by
        rw [mul_sum, sum_subset (Ico_subset_Ico hl' hr') (f := fun k =>
          ((w k - w m : ℝ) : ℂ) * z k) (by
            intro k hk hk'
            simp [hdrop k hk hk']), ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [← add_mul, ← Complex.ofReal_add]
        ring_nf
      rw [heq]
      refine (norm_add_le _ _).trans ((add_le_add ?_ hrest).trans
        (show (w m - c) * D + (B - w m) * D ≤ (B - c) * D by linarith))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcm]
      exact mul_le_mul_of_nonneg_left (hp l r hl hlr.le hr) hcm
  simpa using aux (R - L) L R le_rfl le_rfl (Nat.add_sub_of_le hLR) 0 hb (fun k _ => hw0 k)

theorem flat_abel {W : ℕ} (hw : 0 < W) (z : ℕ → ℂ) (a b : ℕ → ℝ) {B D : ℝ}
    (hb : 0 ≤ B) (hd : 0 ≤ D) (ha : Antitone a) (hh : Monotone b)
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1)
    (hb0 : ∀ k, 0 ≤ b k) (hb1 : ∀ k ∈ Ico W (2*W), b k ≤ B)
    (hp : ∀ l r : ℕ, W ≤ l → l ≤ r → r ≤ 2*W → ‖∑ k ∈ Ico l r, z k‖ ≤ D) :
    ‖∑ k ∈ Ico W (2*W), (b k:ℂ)*(a k:ℂ)*z k‖ ≤ B*D := by
  simp only [mul_assoc]
  refine abel_interval (show W ≤ 2 * W by omega) (fun k => (a k : ℂ) * z k) b
    hb hd (.inl hh) hb0 hb1 ?_
  intro l r hl hlr hr
  simpa only [one_mul] using abel_interval hlr z a zero_le_one hd
    (.inr ha) ha0 (fun k _ => ha1 k)
    (fun i j hi hij hj => hp i j (hl.trans hi) hij (hj.trans hr))

end HXMS19.Boxes
end
