import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.OriginFactor
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.OriginBand
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjSharedPart

private alias wangPackAddLeAdd := add_le_add

/- OriginMass -/
section SourceOriginMass

namespace WangSieve.Origin
open Finset RPoint
noncomputable section

variable {β δ C D T A : ℝ} {I : Finset ℕ}

lemma Frame.harmonic (h : Frame β δ C D T A) :
    (∑ d ∈ Icc 1 ⌊2*T⌋₊, (d:ℝ)⁻¹) ≤ (1+δ⁻¹)*(T*A)^δ := by
  have ht := h.time
  have ht₁ : (1:ℝ) ≤ ⌊2*T⌋₊ := by
    have hx : 1 ≤ ⌊2*T⌋₊ := by rw [Nat.le_floor_iff (by positivity),Nat.cast_one]; linarith
    exact_mod_cast hx
  have hδ := h.delta
  have hh := harmonic_le_one_add_log ⌊2*T⌋₊
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  refine hh.trans ?_
  have hle := (Nat.floor_le (by positivity : 0 ≤ 2*T)).trans h.txa
  rw [add_mul,one_mul,inv_mul_eq_div]
  exact add_le_add (Real.one_le_rpow (ht₁.trans hle) hδ.le)
    ((Real.log_le_rpow_div (by positivity) hδ).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hle hδ.le) hδ.le))

lemma Frame.total (h : Frame β δ C D T A)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (F : Family) :
    (∑ e ∈ Icc 1 ⌊2*T⌋₊, divMass I F e) ≤
      D*(T*A)^δ * ∑ t ∈ I, rowEnergy t (F t) := by
  simp only [divMass,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have ht₀ := Nat.cast_pos.mp (h.pt.trans_le (hi t ht).1)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (rowEnergy_nonneg _ _)
  have hsub : ((Icc 1 ⌊2*T⌋₊).filter (· ∣ t)) ⊆ t.divisors :=
    fun e he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,ht₀.ne'⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((h.tau _ ht₀).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ((hi t ht).2.trans h.txa) h.delta.le) (by linarith [h.pd])

lemma Frame.sum_pairs (h : Frame β δ C D T A)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (F : Family) :
    (∑ a ∈ Icc 1 ⌊2*T⌋₊, ∑ b ∈ Icc 1 ⌊2*T⌋₊, pairCost I F a b) ≤
    2*((1+δ⁻¹)*(T*A)^δ)*(D*(T*A)^δ * ∑ t ∈ I, rowEnergy t (F t)) := by
  let E := Icc 1 ⌊2*T⌋₊
  have he : ∑ a ∈ E, ∑ b ∈ E, pairCost I F a b =
      2*(∑ d ∈ E, (d:ℝ)⁻¹)*(∑ e ∈ E, divMass I F e) := by
    simp only [pairCost,sum_add_distrib]
    conv_lhs => arg 1; rw [sum_comm]
    rw [← two_mul,mul_assoc]
    simp only [mul_sum,sum_mul]
    exact sum_comm
  rw [he]
  have hp : 0 < T*A := by linarith [h.px]
  have hd := h.delta
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.harmonic (by norm_num))
    (h.total hi F) (sum_nonneg fun e _ => divMass_pos I F e) (by positivity)

end
end WangSieve.Origin

end SourceOriginMass

/- OriginRays -/
section SourceOriginRays

namespace WangSieve.Origin
open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

variable {β δ C D T : ℝ} {M L : ℕ} {I : Finset ℕ} {F : Family} {a b : ℕ}
    {R : ℕ → ZPoint → ℝ}

lemma dyadic {k : ℕ} (hM : 0 < M) (hL : 0 < L) (hk : 4*T^2 < 2^(k+1))
    (g : ZPoint → ℝ) (hg : ∀ u, 0 ≤ g u) :
    (∑ u ∈ rays (4*T^2) M L, g u) ≤
      ∑ i ∈ range (k+1), ∑ u ∈ band T M L (2^i), g u := by
  simp only [band,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨_,ho,hle⟩ := (mem_rays_iff (by positivity) hM hL).mp hu
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (ho.rayLength_ge_one hM hL)
    (by norm_num : (1:ℝ) < 2)
  have hjk : j < k+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (hj.trans_lt (hle.trans_lt hk))
  rw [pow_succ'] at hj'
  refine le_trans ?_ (single_le_sum (fun _ _ => ?_) (mem_range.mpr hjk))
  · rw [ite_eq_left ⟨hj,hj'⟩]
  · split_ifs
    · exact hg _
    · exact le_rfl

lemma Frame.ray_sum (h : Frame β δ C D T ((M:ℝ)*L)) (hM : 0 < M) (hL : 0 < L)
    (ha : 1 ≤ a) (ha' : (a:ℝ) ≤ 2*T) (hb : 1 ≤ b) (hb' : (b:ℝ) ≤ 2*T)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (hf : NewOn I F)
    (hr : Decays T M L R) :
    (∑ u ∈ rays (4*T^2) M L, term I F R a b u) ≤
      geomCost δ * (T*((M:ℝ)*L))^δ * (100000 * budget β δ C D T ((M:ℝ)*L) * pairCost I F a b) := by
  have ht := h.time
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by nlinarith : 1 ≤ 4*T^2) (by norm_num : (1:ℝ)<2)
  have hdk := dyad_cost h.delta (hk.trans (h.area.trans
    (le_mul_of_one_le_left (by positivity) ht)))
  have hn : 0 ≤ pairCost I F a b := add_nonneg
    (mul_nonneg (by positivity) (divMass_pos I F a))
    (mul_nonneg (by positivity) (divMass_pos I F b))
  have hp := h.pbudget
  refine (dyadic hM hL hk' (term I F R a b) (fun _ => abs_nonneg _)).trans ?_
  refine (sum_le_sum (fun i hi' => h.on_band hM hL (by positivity : (0:ℝ) < 2^i)
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_of_lt_succ (mem_range.mp hi'))).trans hk) ha ha' hb hb' hi hf hr)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right hdk (by positivity)

end
end WangSieve.Origin

end SourceOriginRays

/- BandMass -/
section SourceBandMass

namespace WangSieve.Band
open Finset RPoint Origin
open scoped Classical
noncomputable section

variable {β δ C D T A : ℝ} {I : Finset ℕ} {F : Family} {g : ℕ}

def sub (I : Finset ℕ) (g : ℕ) := I.filter (g ∣ ·)

lemma baseMass_le (T : ℝ) (I : Finset ℕ) (F : Family) (hg : 0 < g) (a k e : ℕ) :
    baseMass T I F g a k e ≤ divMass (sub (sub I g) k) F e := by
  let J := innerSet T I g a k e
  have hj : J.image (g * ·) ⊆ (sub (sub I g) k).filter (e ∣ ·) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨_,hx,_,hk,he,_⟩ := mem_filter.mp hx
    have ht := dvd_mul_left x g
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,dvd_mul_right _ _⟩,
      dvd_trans hk ht⟩,dvd_trans he ht⟩
  have hinj : Set.InjOn (g * ·) ↑J := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hg he
  unfold divMass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hj (fun t _ _ => rowEnergy_nonneg t (F t)))
  rw [sum_image hinj]
  exact le_rfl

lemma bandPair_le (T : ℝ) (I : Finset ℕ) (F : Family) (hg : 0 < g) (a k p q : ℕ) :
    bandPair T I F g a k p q ≤ pairCost (sub (sub I g) k) F p q :=
  wangPackAddLeAdd (mul_le_mul_of_nonneg_left (baseMass_le T I F hg a k p) (by positivity))
    (mul_le_mul_of_nonneg_left (baseMass_le T I F hg a k q) (by positivity))

def countCost (δ D T A : ℝ) := D*(T*A)^δ
def harmCost (δ T A : ℝ) := 2*((1+δ⁻¹)*(T*A)^δ)
def familyMass (I : Finset ℕ) (F : Family) := ∑ t ∈ I, rowEnergy t (F t)
def short (T : ℝ) := Icc 1 ⌊2*T⌋₊
def block (T : ℝ) (I : Finset ℕ) (F : Family) (g a : ℕ) :=
  ∑ k ∈ short T, ∑ p ∈ short T, ∑ q ∈ short T, bandPair T I F g a k p q

lemma count_pos (h : Frame β δ C D T A) : 0 < countCost δ D T A := by
  have := h.pt
  have := h.pd
  have ha : 0 < A := by linarith [h.pa]
  unfold countCost
  positivity

lemma harm_pos (h : Frame β δ C D T A) : 0 < harmCost δ T A := by
  have := h.pt
  have := h.delta
  have ha : 0 < A := by linarith [h.pa]
  unfold harmCost
  positivity

lemma sum_block (h : Frame β δ C D T A) (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T)
    (F : Family) (hg : 0 < g) (a : ℕ) :
    block T I F g a ≤ harmCost δ T A * countCost δ D T A ^ 2 * divMass I F g := by
  have hc := count_pos h
  have hh := harm_pos h
  have hj : ∀ t ∈ sub I g, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T := fun t ht => hi t (mem_filter.mp ht).1
  have hk (k : ℕ) :
      (∑ p ∈ short T, ∑ q ∈ short T, bandPair T I F g a k p q) ≤
        (harmCost δ T A * countCost δ D T A) * divMass (sub I g) F k := by
    have hm := h.sum_pairs (I:=sub (sub I g) k) (fun t ht => hj t (mem_filter.mp ht).1) F
    rw [mul_assoc]
    exact (sum_le_sum fun p _ => sum_le_sum fun q _ => bandPair_le T I F hg a k p q).trans hm
  refine (sum_le_sum (s:=short T) (fun k _ => hk k)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.total hj F) (mul_pos hh hc).le).trans_eq
    (by unfold countCost divMass sub; ring)

end
end WangSieve.Band

end SourceBandMass

/- BandTotal -/
section SourceBandTotal

namespace WangSieve.Band
open Finset RPoint Origin
open scoped Classical
noncomputable section

variable {β δ C D T A : ℝ} {I : Finset ℕ}

def groupMass (T : ℝ) (I : Finset ℕ) (F : Family) (g : ℕ) :=
  ∑ a ∈ g.divisors, ∑ _b ∈ a.divisors, ∑ _e0 ∈ (g/a).divisors, block T I F g a

lemma count_le (h : Frame β δ C D T A) {n : ℕ} (hn : 0 < n) (hn' : (n:ℝ) ≤ 2*T) :
    (n.divisors.card:ℝ) ≤ countCost δ D T A :=
  (h.tau n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (hn'.trans h.txa) h.delta.le) (by linarith [h.pd]))

lemma sum_group (h : Frame β δ C D T A) (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T)
    (F : Family) {g : ℕ} (hg : g ∈ short T) :
    groupMass T I F g ≤ harmCost δ T A * countCost δ D T A ^ 5 * divMass I F g := by
  have hc := count_pos h
  have hh := harm_pos h
  have hw := divMass_pos I F g
  have hg0 := (mem_Icc.mp hg).1
  have hg' := (Nat.le_floor_iff (by have := h.pt; positivity : 0 ≤ 2*T)).mp (mem_Icc.mp hg).2
  let X := countCost δ D T A
  let Y := harmCost δ T A * X^2 * divMass I F g
  have hx : 0 < X := hc
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hbound (a : ℕ) (ha : a ∈ g.divisors) :
      (∑ _b ∈ a.divisors, ∑ _e0 ∈ (g/a).divisors, block T I F g a) ≤ X*(X*Y) := by
    have ha0 := Nat.pos_of_mem_divisors ha
    have ha' := Nat.le_of_dvd hg0 (Nat.mem_divisors.mp ha).1
    have hb := count_le h ha0 ((Nat.cast_le.mpr ha').trans hg')
    have he := count_le h ((Nat.one_le_div_iff ha0).mpr ha')
      ((Nat.cast_le.mpr (Nat.div_le_self g a)).trans hg')
    refine (sum_le_sum (s:=a.divisors) fun _ _ =>
      sum_le_sum (s:=(g/a).divisors) fun _ _ => sum_block h hi F hg0 a).trans ?_
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul hb (mul_le_mul_of_nonneg_right he hy) (mul_nonneg (by positivity) hy) hc.le
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (count_le h hg0 hg') (by positivity : 0 ≤ X*(X*Y))).trans_eq
    (by unfold Y X; ring)

lemma sum_all (h : Frame β δ C D T A) (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T)
    (F : Family) :
    (∑ g ∈ short T, groupMass T I F g) ≤
      harmCost δ T A * countCost δ D T A ^ 6 * familyMass I F := by
  refine (sum_le_sum fun _ hg => sum_group h hi F hg).trans ?_
  rw [← mul_sum]
  have hc := count_pos h
  have hh := harm_pos h
  exact (mul_le_mul_of_nonneg_left (h.total hi F)
    (by positivity : 0 ≤ harmCost δ T A * countCost δ D T A ^ 5)).trans_eq
      (by unfold countCost familyMass; ring)

end
end WangSieve.Band

end SourceBandTotal

/- BandDyads -/
section SourceBandDyads

namespace WangSieve.Band
open Finset RPoint Origin
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

variable {β δ C D T : ℝ} {M L : ℕ} {I : Finset ℕ} {F : Family}

lemma abs_summed {s : Finset ℕ} {f g : ℕ → ℝ} {B : ℝ} (h : ∀ x ∈ s, |f x| ≤ B*g x) :
    |∑ x ∈ s, f x| ≤ B*∑ x ∈ s, g x := by
  rw [mul_sum]
  exact (abs_sum_le_sum_abs f s).trans (sum_le_sum h)

lemma layer {B : ℝ} (h : Frame β δ C D T ((M:ℝ)*L))
    (hM : 0 < M) (hL : 0 < L)
    {g a b e0 k p q : ℕ}
    (hh : ∀ V : ℝ, 0 < V → V ≤ 4*T^2 →
      (∑ u ∈ band T M L V, |grouped T M L I F g a b e0 k p q u|) ≤
      B * bandBudget β δ C D T ((M:ℝ)*L) * bandPair T I F g a k p q) :
    |(μ k:ℝ) * ∑ u ∈ rays (4*T^2) M L, grouped T M L I F g a b e0 k p q u| ≤
      geomCost δ * (T*((M:ℝ)*L))^δ * B * bandBudget β δ C D T ((M:ℝ)*L) *
        bandPair T I F g a k p q := by
  have ht := h.time
  obtain ⟨l,hl,hl'⟩ := exists_nat_pow_near (by nlinarith : 1 ≤ 4*T^2) (by norm_num : (1:ℝ)<2)
  have hdk := dyad_cost h.delta (hl.trans (h.area.trans (le_mul_of_one_le_left (by positivity) ht)))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_mob _)).trans
    ((abs_sum_le_sum_abs _ _).trans ?_)
  refine (dyadic hM hL hl' _ (fun _ => abs_nonneg _)).trans ?_
  refine (sum_le_sum (fun i hi' => hh (2^i) (by positivity)
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_of_lt_succ (mem_range.mp hi'))).trans hl))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  have hn := (sum_nonneg (s:=band T M L 1)
    (fun u _ => abs_nonneg (grouped T M L I F g a b e0 k p q u))).trans
      (hh 1 zero_lt_one (by nlinarith))
  exact (mul_le_mul_of_nonneg_right hdk hn).trans_eq (by ring)

end
end WangSieve.Band

end SourceBandDyads

/- BandPower -/
section SourceBandPower

namespace WangSieve.Band
open Origin RPoint
noncomputable section

variable {β δ C D T A V n z a b m : ℝ}

lemma ratio_power (h : Frame β δ C D T A) (hv : 0 < V) (hv' : V ≤ 4*T^2)
    (hz : 1 ≤ z) :
    (max z (8*V^2/A)/z)^β ≤ 1 + (8*V^2/A)/z * (128*(max 1 (T^4/A))^(β-1)) := by
  have hp : 0 < A := by linarith [h.pa]
  have hz0 := zero_lt_one.trans_le hz
  let Z := max 1 (T^4/A)
  have hZ : 1 ≤ Z := le_max_left _ _
  have hZ0 := zero_lt_one.trans_le hZ
  rcases max_choice z (8*V^2/A) with he|he
  · rw [he,div_self hz0.ne',Real.one_rpow]
    exact le_add_of_nonneg_right (by positivity)
  rw [he]
  let U := 8*V^2/A/z
  have hu : 0 < U := by unfold U; positivity
  have hu' : U ≤ 128*Z := by
    have hc : 8*V^2/A ≤ 128*(T^4/A) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hv.le hv' 2]) hp.le
    exact (div_le_self (by positivity) hz).trans
      (hc.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  have h1 : (128:ℝ)^(β-1) ≤ 128 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 128)
      (by linarith [h.beta'] : β-1 ≤ 1)).trans_eq (Real.rpow_one _)
  have h2 := Real.rpow_le_rpow hu.le hu' (sub_nonneg.mpr h.beta)
  rw [Real.mul_rpow (by norm_num) hZ0.le] at h2
  calc
    U^β = U * U^(β-1) := by rw [Real.rpow_sub_one hu.ne']; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))) hu.le

set_option maxHeartbeats 600000 in
lemma numerical (h : Frame β δ C D T A) (hv : 0 < V) (hv' : V ≤ 4*T^2)
    (hz : 1 ≤ z) (hn : 1 ≤ n) (hn' : n ≤ 2*T) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ a)
    (he : a*z = n) (hm : 0 ≤ m) (hm' : m ≤ 1) (hmv : m*(n*b*V) ≤ T^2) :
    (A/T^2)*(n^2*b/a)*m*((2*T/n)^2 + (max z (8*V^2/A)/z)^β) ≤
      10000*ampSize β T A := by
  have hp : 0 < A := by linarith [h.pa]
  have hz0 := zero_lt_one.trans_le hz
  have hn0 := zero_lt_one.trans_le hn
  have ht := h.pt
  let Z := (max 1 (T^4/A))^(β-1)
  have hZ : 0 < Z := by unfold Z; positivity
  have hmain : (A/T^2)*(n^2*b/a)*m*((2*T/n)^2 + 1) ≤ 8*A := by
    have h1 : b/a*m ≤ 1 :=
      (mul_le_of_le_one_left hm ((div_le_one ha).mpr hb')).trans hm'
    have h2 : 4 + n^2/T^2 ≤ 8 := by
      have : n^2/T^2 ≤ 4 := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith [pow_le_pow_left₀ hn0.le hn' 2])
      linarith
    calc
      _ = (4+n^2/T^2)*(b/a*m)*A := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) h1).trans h2) hp.le
  have herr : (A/T^2)*(n^2*b/a)*m*(8*V^2/A/z*(128*Z)) ≤ 4096*T^2*Z := by
    calc
      _ = (m*(n*b*V)/T^2)*V*(1024*Z) := by rw [← he]; field_simp; ring
      _ ≤ 1*(4*T^2)*(1024*Z) := by
        have hc := (div_le_one (by positivity : 0 < T^2)).mpr hmv
        gcongr
      _ = _ := by ring
  have hcost := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((2*T/n)^2))
    (ratio_power h hv hv' hz)) (by positivity : 0 ≤ (A/T^2)*(n^2*b/a)*m)
  refine hcost.trans ?_
  change _ * (_ + (1+8*V^2/A/z*(128*Z))) ≤ 10000*(A+T^2*Z)
  rw [← add_assoc,mul_add]
  linarith only [hmain,herr,hp,mul_pos (sq_pos_of_pos ht) hZ]

end
end WangSieve.Band

end SourceBandPower

/- BandScaleCost -/
section SourceBandScaleCost

namespace WangSieve.Band
open Origin RPoint
noncomputable section

variable {β δ C D T A V n z a b m : ℝ}

lemma factors (h : Frame β δ C D T A) (hv : 0 < V) (hv' : V ≤ 4*T^2)
    (hz : 1 ≤ z) (hzn : z ≤ n) (hn' : n ≤ 2*T)
    {H d : ℕ} (hH : 1 ≤ H) (hd : 1 ≤ d) (he : (H:ℝ)*d = n) :
    psi H * psi d * (2*T/n * (max z (8*V^2/A)/z))^δ ≤
      n * (D^3 * (T*A)^(7*δ)) := by
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hv1 : (H:ℝ) ≤ 2*T := (le_mul_of_one_le_right (by positivity) hd1).trans (he.le.trans hn')
  have hv2 : (d:ℝ) ≤ 2*T := (le_mul_of_one_le_left (by positivity) hH1).trans (he.le.trans hn')
  have h1 := h.psi_bound hH hv1
  have h2 := h.psi_bound hd hv2
  have ht := h.pt
  have hp : 0 < A := by linarith [h.pa]
  have hn : 1 ≤ n := hz.trans hzn
  have hq := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*T) (zero_lt_one.trans_le hz) hzn
  have h3 := Real.rpow_le_rpow (by positivity)
    ((mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ max z (8*V^2/A)/z)).trans
      (h.product hz (hzn.trans hn') hv hv')) h.delta.le
  have h4 := one_le_mul_of_one_le_of_one_le h.pd
    (Real.one_le_rpow (by linarith [h.px] : 1 ≤ T*A) h.delta.le)
  have hD := h.pd
  refine (mul_le_mul (mul_le_mul h1 h2 (psi_nonneg _) (by positivity)) h3
    (by positivity) (by positivity)).trans ?_
  refine (le_mul_of_one_le_right (by positivity) h4).trans_eq ?_
  rw [show (7:ℝ)*δ = δ + δ + 4*δ + δ by ring,
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ T*A)]
  have hx : 0 < T*A := by positivity
  rw [Real.rpow_add hx,Real.rpow_add hx,Real.rpow_add hx,← he]
  norm_num
  ring

set_option maxHeartbeats 700000 in
lemma combine (h : Frame β δ C D T A) (hv : 0 < V) (hv' : V ≤ 4*T^2)
    (hz : 1 ≤ z) (hn : 1 ≤ n) (hn' : n ≤ 2*T) (ha : 1 ≤ a) (hb : 0 < b) (hb' : b ≤ a)
    (he : a*z = n) (hm : 0 ≤ m) (hm' : m ≤ 1) (hmv : m*(n*b*V) ≤ T^2)
    {g e f p : ℝ} (hg : 0 < g) (he1 : 0 < e) (hf : 0 < f) (hpp : 0 < p) (heq : g*e = n)
    {H d : ℕ} (hH : 1 ≤ H) (hd : 1 ≤ d) (hHd : (H:ℝ)*d = n) :
    A/T^2 * (g*b*psi H / (a*p)) * m *
      (e/f * (p * (psi d * (C * (2*T/n * (max z (8*V^2/A)/z))^δ *
        ((2*T/n)^2 + (max z (8*V^2/A)/z)^β))))) ≤
    bandBudget β δ C D T A * f⁻¹ := by
  have ht := h.pt
  have hp : 0 < A := by linarith [h.pa]
  have hD := h.pd
  have hc := h.pc
  have hzn : z ≤ n := (le_mul_of_one_le_left (by positivity) ha).trans_eq he
  have hF := factors h hv hv' hz hzn hn' hH hd hHd
  let W := (2*T/n * (max z (8*V^2/A)/z))^δ
  let L := (2*T/n)^2 + (max z (8*V^2/A)/z)^β
  have hl : 0 ≤ L := by unfold L; positivity
  calc
    _ = A/T^2 * (n*b/a) * m * L * C * (psi H * psi d * W) * f⁻¹ := by
      unfold L W
      rw [← heq]
      field_simp
    _ ≤ A/T^2 * (n*b/a) * m * L * C * (n * (D^3 * (T*A)^(7*δ))) * f⁻¹ := by gcongr
    _ = ((A/T^2)*(n^2*b/a)*m*L) * (C * (D^3 * (T*A)^(7*δ))) * f⁻¹ := by ring
    _ ≤ _ := by
      have hbnd := numerical h hv hv' hz hn hn' (zero_lt_one.trans_le ha) hb hb' he hm hm' hmv
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbnd
        (by positivity : 0 ≤ C*(D^3 * (T*A)^(7*δ)))) (by positivity : 0 ≤ f⁻¹)).trans_eq
        (by unfold bandBudget; ring)

end
end WangSieve.Band

end SourceBandScaleCost

/- BandScaleMain -/
section SourceBandScaleMain

namespace WangSieve
open Finset RPoint Origin DualMath
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

lemma shareFactor_bound (g a b e0 : ℕ) :
    |shareFactor g a b e0| ≤ (g:ℝ)*b*psi (sharedPart g a) / (a*psi (sharedLine g a)) := by
  let Q := (g:ℝ)*b*psi (sharedPart g a) / (a*psi (sharedLine g a))
  have hp : 0 ≤ Q := div_nonneg
    (mul_nonneg (by positivity) (psi_nonneg _)) (mul_nonneg (by positivity) (psi_nonneg _))
  have he : shareFactor g a b e0 = (μ (a/b):ℝ) * (μ e0:ℝ) * Q := by unfold shareFactor Q; ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_left hp ((mul_le_of_le_one_left (abs_nonneg _) (abs_mob _)).trans (abs_mob _))

set_option maxHeartbeats 600000 in
theorem band_scale : BandScale := by
  intro β δ C D T A V g a b e0 e1 e2 h hv hv' hg hga hab _ he1 he2 hn
  have ha := Nat.pos_of_mem_divisors hga
  have hb := Nat.pos_of_mem_divisors hab
  have hag := (Nat.mem_divisors.mp hga).1
  have hb' : (b:ℝ) ≤ a := Nat.cast_le.mpr (Nat.le_of_dvd ha (Nat.mem_divisors.mp hab).1)
  have hh := NeZero.pos (sharedPart g a)
  have hj := sharedLine_pos hg hag
  have : NeZero (sharedLine g a) := ⟨hj.ne'⟩
  have hjp := psi_pos (sharedLine g a)
  have hd := Nat.mul_pos (sharedLevel_pos hg hag) he1
  let m := min 1 (T^2 / ((g:ℝ)*b*e1*e2*V))
  have hm : 0 ≤ m := by unfold m; positivity
  have hmv : m*(g*(e1:ℝ)*b*V) ≤ T^2 := by
    have h2 : (1:ℝ) ≤ e2 := by exact_mod_cast he2
    have hl : m*((g:ℝ)*b*e1*e2*V) ≤ T^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ m*(g*(e1:ℝ)*b*V)) h2).trans
      (by convert hl using 1; ring)
  let d := sharedLevel g a * e1
  let z : ℝ := (sharedLine g a:ℝ)*d
  have hz : 1 ≤ z := by unfold z d; exact_mod_cast (Nat.mul_pos hj hd : 1 ≤ _)
  have hzn : (a:ℝ)*z = g*(e1:ℝ) := by
    have he : a*(sharedLine g a * d) = g*e1 := by
      unfold d
      rw [← mul_assoc (sharedLine g a),sharedLine_eq hg hag,← mul_assoc,Nat.mul_div_cancel' hag]
    unfold z
    exact_mod_cast he
  have heq : (sharedPart g a:ℝ)*d = g*(e1:ℝ) := by
    have he : sharedPart g a*d = g*e1 := by unfold d; rw [← mul_assoc,sharedLevel_eq hg hag]
    exact_mod_cast he
  have hn' : (1:ℝ) ≤ g*(e1:ℝ) := by exact_mod_cast Nat.mul_pos hg he1
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hT := h.pt
  have hA : 0 < A := by linarith [h.pa]
  have hc := h.pc
  have he : 0 ≤ bandEntry β δ C T A V g a e1 := by
    unfold bandEntry
    have hp := psi_nonneg (sharedLevel g a * e1)
    dsimp only
    positivity
  rw [bandWeight]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shareFactor_bound g a b e0) (by positivity : 0 ≤ A/T^2)) hm)
    (by positivity : 0 ≤ (e1:ℝ)/e2 * bandEntry β δ C T A V g a e1)).trans
    (Band.combine h hv hv' hz hn' hn ha1 (by positivity) hb' hzn hm (min_le_left _ _) hmv
      (by positivity : (0:ℝ) < g) (by positivity : (0:ℝ) < e1) (by positivity) hjp rfl hh hd heq)

end
end WangSieve

end SourceBandScaleMain

/- BandFinal -/
section SourceBandFinal

namespace WangSieve
open Finset Origin Band
open scoped Classical
noncomputable section

namespace Band

def finalCost (δ B C D : ℝ) := geomCost δ * B * 10000 * C * D^3 * 2 * (1+δ⁻¹) * D^6

lemma cost_eq {X : ℝ} (hx : 0 < X) (δ B C D Y W : ℝ) :
    (geomCost δ * X^δ * B * (10000 * C * D^3 * X^(7*δ) * Y)) *
      (2*((1+δ⁻¹)*X^δ) * (D*X^δ)^6 * W) =
      finalCost δ B C D * X^(15*δ) * Y * W := by
  have he : X^(15*δ) = X^δ * X^(7*δ) * X^δ * (X^δ)^6 := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
    push_cast
    ring_nf
  rw [he,finalCost]
  ring

end Band

set_option maxHeartbeats 900000 in
theorem dual_side_estimate (hA : Aggregate) (hB : BandSum) {β : ℝ}
    (hβ : 1 ≤ β) (hβ' : β ≤ 2) (h : FirstExp β) : DualSideEstimate β := by
  intro ε hε
  let δ := ε/15
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hb,hb'⟩ := hB
  obtain ⟨C,hc,hc'⟩ := h δ hδ
  obtain ⟨D,hd,hd'⟩ := divisor_cost hδ
  refine ⟨max 1 (finalCost δ B C D),le_max_left _ _,?_⟩
  intro T M L ht hM hL ha I hi F hf
  let A := (M:ℝ)*L
  have hp : 0 < A := by unfold A; positivity
  have hx : 0 < T*A := by positivity
  have fr : Frame β δ C D T ((M:ℝ)*L) := ⟨hβ,hβ',hδ,hc,hd,ht,ha,hd',hc'⟩
  have hM' : 0 < M := by omega
  have hL' : 0 < L := by omega
  let Y := geomCost δ * (T*A)^δ * B * bandBudget β δ C D T A
  have hh := size_pos (β:=β) (T:=T) hp
  have hy : 0 ≤ Y := by
    have := geomCost_pos hδ
    unfold Y bandBudget
    positivity
  have hu : |dualError T M L I F| ≤ Y * ∑ g ∈ short T, groupMass T I F g := by
    rw [hA T M L ht hM' hL' I hi F hf]
    unfold groupMass block short
    refine abs_summed fun g hg => abs_summed fun a ha' => abs_summed fun b hb'' =>
      abs_summed fun e0 he => abs_summed fun k hk => abs_summed fun p hp' =>
      abs_summed fun q hq => ?_
    exact Band.layer fr hM' hL' (fun _ hv hv' => hb' fr hM' hL' hv hv' hi hf
      (mem_Icc.mp hg).1 ha' hb'' he (mem_Icc.mp hk).1 (mem_Icc.mp hp').1 (mem_Icc.mp hq).1)
  have hm := hu.trans (mul_le_mul_of_nonneg_left (sum_all fr hi F) hy)
  have hw : 0 ≤ familyMass I F := sum_nonneg fun t _ => rowEnergy_nonneg t (F t)
  have heq := cost_eq hx δ B C D (ampSize β T A) (familyMass I F)
  rw [show 15*δ=ε by unfold δ; ring] at heq
  rw [mul_assoc T (M:ℝ)]
  exact (hm.trans_eq heq).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hh.le) hw)

end
end WangSieve

end SourceBandFinal

/- OriginMain -/
section SourceOriginMain

namespace WangSieve
open Finset Origin
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

namespace Origin

def globalCost (δ C D : ℝ) := geomCost δ * 100000 * 4110 * C * D * 2 * (1+δ⁻¹) * D

lemma combine {β T A : ℝ} (ht : 1 ≤ T) (ha : 0 < A) (δ C D W : ℝ) :
    (geomCost δ * (T*A)^δ * 100000 * budget β δ C D T A) *
      (2*((1+δ⁻¹)*(T*A)^δ) * (D*(T*A)^δ * W)) =
    globalCost δ C D * (T*A)^(8*δ) * ampSize β T A * W := by
  unfold globalCost budget
  rw [show (8:ℝ)*δ=δ+5*δ+δ+δ by ring]
  have hp : 0 < T*A := by positivity
  rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp]
  ring

set_option maxHeartbeats 500000 in
lemma Frame.finish {β δ C D T : ℝ} {M L : ℕ} {I : Finset ℕ}
    (h : Frame β δ C D T ((M:ℝ)*L)) (hM : 0 < M) (hL : 0 < L)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) {F : Family} (hf : NewOn I F)
    {R : ℕ → ZPoint → ℝ} (hr : Decays T M L R) :
    |origError T M L I F R| ≤
      globalCost δ C D * (T*(M:ℝ)*L)^(8*δ) * ampSize β T ((M:ℝ)*L) *
        ∑ t ∈ I, rowEnergy t (F t) := by
  let K := ⌊2*T⌋₊
  let Y := geomCost δ * (T*((M:ℝ)*L))^δ * 100000 * budget β δ C D T ((M:ℝ)*L)
  have ht := h.pt
  have hy : 0 ≤ Y := by
    have := h.pbudget
    have := geomCost_pos h.delta
    unfold Y
    positivity
  have hit (t : ℕ) (htI : t ∈ I) : 0 < t ∧ t ≤ K :=
    ⟨Nat.cast_pos.mp (ht.trans_le (hi t htI).1), Nat.le_floor (hi t htI).2⟩
  have hb (t : ℕ) (htK : t ∈ Icc 1 K) : 1 ≤ t ∧ (t:ℝ) ≤ 2*T :=
    ⟨(mem_Icc.mp htK).1,(Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp htK).2⟩
  rw [expand _ _ _ hit,mul_assoc T (M:ℝ),← combine h.time (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_pairs hi F) hy)
  calc
    _ ≤ ∑ u ∈ rays (4*T^2) M L, ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, term I F R a b u := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
    _ = ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, ∑ u ∈ rays (4*T^2) M L, term I F R a b u := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [mul_sum]
      refine sum_le_sum fun b hb' => ?_
      exact (h.ray_sum hM hL (hb a ha).1 (hb a ha).2 (hb b hb').1 (hb b hb').2 hi hf hr).trans_eq
        (by ring)

end Origin

theorem origin_estimate {β : ℝ} (hβ : 1 ≤ β) (hβ' : β ≤ 2) (h : FirstExp β) :
    OriginEstimate β := by
  intro ε hε
  let δ := ε/8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hc,hc'⟩ := h δ hd
  obtain ⟨D,hD,hD'⟩ := divisor_cost hd
  refine ⟨max 1 (globalCost δ C D),le_max_left _ _,?_⟩
  intro T M L ht hM hL ha I hi F hf R hr
  have hs : Frame β δ C D T ((M:ℝ)*L) := ⟨hβ,hβ',hd,hc,hD,ht,ha,hD',hc'⟩
  have hh := hs.finish (by omega) (by omega) hi hf hr
  rw [show 8*δ = ε by unfold δ; ring] at hh
  have hpos : 0 < ampSize β T ((M:ℝ)*L) := size_pos (by positivity)
  have hw : 0 ≤ ∑ t ∈ I, rowEnergy t (F t) := sum_nonneg fun _ _ => rowEnergy_nonneg _ _
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hpos.le) hw)

end
end WangSieve

end SourceOriginMain
