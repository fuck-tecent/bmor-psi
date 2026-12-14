import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.KernelDecomp
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.MobiusTail

open Finset

namespace GoldbachDenseDivisors

noncomputable section

abbrev prodNat (x : ℕ × ℕ) := x.1 * x.2

def sourcePairs (N a q J K : ℕ) :=
  (S_fn N a q J).filter (fun x => K < prodNat x)

def pairOK (R G G₀ gap k l : ℕ) : Prop :=
  R ≤ G * k.lcm l ∧ k.gcd l ≤ G₀ ∧ k.gcd l ∣ gap

instance (R G G₀ gap k l : ℕ) : Decidable (pairOK R G G₀ gap k l) := by
  unfold pairOK
  infer_instance

def pairForm (N a q t J K R G G₀ : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ sourcePairs N a q J K,
    ∑ y ∈ (sourcePairs N a t J K).filter
      (fun y => pairOK R G G₀ (max q t - min q t) (prodNat x) (prodNat y)),
      w_fn x * w_fn y * f (prodNat x) (prodNat y)

lemma prod_source {N a q J K : ℕ} {x : ℕ × ℕ} (hx : x ∈ sourcePairs N a q J K) :
    0 < prodNat x ∧ prodNat x ≤ N ∧ (prodNat x).Coprime (a*q) := by
  have hx' := (mem_filter.mp hx).1
  obtain ⟨_, hN, hc⟩ := mem_filter.mp hx'
  exact ⟨lt_of_le_of_lt (Nat.zero_le K) (mem_filter.mp hx).2,
    hN, hc.coprime_dvd_right (dvd_mul_right _ _)⟩

lemma lcm_of_gcd_eq {k l g : ℕ} (hg : k.gcd l = g) : k.lcm l = k * (l/g) := by
  subst g
  by_cases hk : k = 0
  · simp [hk]
  have hp := Nat.gcd_pos_of_pos_left l (Nat.pos_of_ne_zero hk)
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [Nat.gcd_mul_lcm]
  calc k*l = k*(k.gcd l * (l / k.gcd l)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)]
       _ = _ := by ring

private def densityLo (R G Y c : ℕ) := max ((R-1)/(G*c)) (R/(c*Y))

private lemma density_interval {k c R G Y : ℕ} (hR : 0 < R) (hc : 0 < c)
    (hG : 0 < G) (hY : 0 < Y) :
    (R ≤ G * (k*c) ∧ k*c ≤ R ∧ R < k*c*Y) ↔
      densityLo R G Y c < k ∧ k ≤ R/c := by
  rw [densityLo, max_lt_iff, Nat.div_lt_iff_lt_mul (Nat.mul_pos hG hc),
    Nat.div_lt_iff_lt_mul (Nat.mul_pos hc hY), Nat.le_div_iff_mul_le hc]
  rw [show G * (k*c) = k*(G*c) by ring, Nat.mul_assoc k c Y]
  omega

lemma density_row_bound {C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C * (X : ℝ) ^ (4/5 : ℝ))
    (N a q t J K R G G₀ Y D l : ℕ) (I : Finset ℕ)
    (hN : 3 ≤ N) (ha : 0 < a) (hq : 0 < q) (hJ : 0 < J)
    (hl : 0 < l) (hlt : l.Coprime (a*t)) (hR : 0 < R) (hG : 0 < G) (hY : 0 < Y)
    (hI : I.card ≤ R) (hτl : (l.divisors.card : ℝ) ≤ B)
    (hτg : ∀ g ∈ l.divisors, (g.divisors.card : ℝ) ≤ B)
    (hτu : ∀ g ∈ l.divisors, ∀ u : ℕ, 1 ≤ u → u ≤ g →
      ((u*(a*q*N)*(l/g)).divisors.card : ℝ) ≤ B) :
    |∑ x ∈ (sourcePairs N a q J K).filter
        (fun x => pairOK R G G₀ (max q t - min q t) (prodNat x) l),
      w_fn x * F_AA_dens N a q t D (prodNat x) l R Y I| ≤
      (R : ℝ) * (2*C*B^4*(3+Real.log (N : ℝ))^3 *
        ((G₀ : ℝ)/(J : ℝ))^(1/5 : ℝ)) / (l : ℝ) := by
  classical
  let gap := max q t - min q t
  let T := l.divisors.filter (fun g => g ≤ G₀ ∧ g ∣ gap)
  let P := fun g k => densityLo R G Y (l/g) < k ∧ k ≤ R/(l/g)
  let Z := (I.card : ℝ) * (D.totient : ℝ) / (D : ℝ)
  let A := fun g : ℕ => Z * (g : ℝ)/(l : ℝ)
  let V := fun g : ℕ => ((S_fn N a q J).filter (fun x =>
    K < prodNat x ∧ densityLo R G Y (l/g) < prodNat x ∧ prodNat x ≤ R/(l/g) ∧
      (prodNat x).gcd l = g ∧ g*1 ∣ prodNat x))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hZR : Z ≤ R := by
    by_cases hD : D = 0
    · simp [Z, hD]
    have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
    apply (div_le_iff₀ hD').mpr
    exact mul_le_mul (by exact_mod_cast hI) (by exact_mod_cast Nat.totient_le D)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hA (g : ℕ) : 0 ≤ A g := by dsimp [A]; positivity
  have hc (g : ℕ) (hg : g ∈ l.divisors) : 0 < l/g :=
    Nat.div_pos (Nat.le_of_dvd hl (Nat.dvd_of_mem_divisors hg)) (Nat.pos_of_mem_divisors hg)
  have rewriteRow :
      (∑ x ∈ (sourcePairs N a q J K).filter (fun x => pairOK R G G₀ gap (prodNat x) l),
        w_fn x * F_AA_dens N a q t D (prodNat x) l R Y I) =
        ∑ g ∈ T, A g * ∑ x ∈ V g, w_fn x / (prodNat x : ℝ) := by
    have hV (g : ℕ) :
        V g = (sourcePairs N a q J K).filter (fun x => (prodNat x).gcd l = g ∧ P g (prodNat x)) := by
      ext x
      simp only [V, sourcePairs, P, mem_filter, Nat.mul_one]
      constructor
      · tauto
      · rintro ⟨⟨hs,hk⟩, rfl, hlo, hhi⟩
        exact ⟨hs,hk,hlo,hhi,rfl,Nat.gcd_dvd_left _ _⟩
    simp_rw [hV, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    let k := prodNat x
    let g := k.gcd l
    have hk := (prod_source hx).1
    have hg : g ∈ l.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hl.ne'⟩
    have hslice := density_interval (k := k) hR (hc g hg) hG hY
    have hs := lcm_of_gcd_eq (k := k) (l := l) rfl
    have hdrop (d : ℕ) (hd : d ≠ g) : ¬((prodNat x).gcd l = d ∧ P d (prodNat x)) :=
      fun z => hd z.1.symm
    by_cases hgT : g ∈ T
    swap
    · have hp : ¬pairOK R G G₀ gap k l := fun z => hgT (mem_filter.mpr ⟨hg,z.2⟩)
      rw [ite_eq_right hp]
      exact (sum_eq_zero fun d hd => by
        rw [ite_eq_right (hdrop d (fun h => hgT (h ▸ hd))), mul_zero]).symm
    rw [sum_eq_single_of_mem g hgT (fun d _ hd => by rw [ite_eq_right (hdrop d hd), mul_zero])]
    by_cases hp : pairOK R G G₀ gap k l
    · rw [ite_eq_left hp]
      obtain ⟨b, _, hroot⟩ := crtRoots_eq_singleton hk hl (prod_source hx).2.2 hlt hp.2.2
      unfold F_AA_dens
      by_cases hperiod : k.lcm l ≤ R ∧ R < k.lcm l * Y
      · have p : P g k := hslice.mp (hs ▸ ⟨hp.1, hperiod⟩)
        rw [ite_eq_left hperiod, hroot, sum_singleton, ite_eq_left ⟨rfl,p⟩]
        dsimp only [A, Z]
        have hkl := Nat.gcd_mul_lcm k l
        have hkl' : (g : ℝ)*(k.lcm l : ℝ) = (k : ℝ)*(l : ℝ) := by exact_mod_cast hkl
        change w_fn x * (_ / ((D : ℝ)*(k.lcm l : ℝ))) = _ * (w_fn x / (k : ℝ))
        rw [div_mul_eq_div_div]
        by_cases hD : D = 0
        · simp [hD]
        have hkp : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        have hlp : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
        have hsp : (k.lcm l : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hk hl).ne'
        field_simp
        linear_combination -(w_fn x*(I.card : ℝ))*hkl'
      · have nh : ¬P g k := fun h => hperiod (hs ▸ (hslice.mpr h).2)
        rw [ite_eq_right hperiod, ite_eq_right (fun z => nh z.2), mul_zero, mul_zero]
    · rw [ite_eq_right hp]
      have hu := (mem_filter.mp hgT).2
      have nh : ¬ P g k := fun p => hp ⟨hs ▸ (hslice.mpr p).1,hu⟩
      rw [ite_eq_right (fun z => nh z.2), mul_zero]
  rw [rewriteRow]
  let W := 2*C*B^3*(3+Real.log (N : ℝ))^3
  have hW : 0 ≤ W := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
    dsimp [W]; positivity
  have hterm (g : ℕ) (hg : g ∈ T) :
      |A g * ∑ x ∈ V g, w_fn x / (prodNat x : ℝ)| ≤
        (R : ℝ) * W * ((G₀ : ℝ)/(J : ℝ))^(1/5 : ℝ) / (l : ℝ) := by
    obtain ⟨hg',hG₀,_⟩ := mem_filter.mp hg
    have hgp := Nat.pos_of_mem_divisors hg'
    have hrow := x_sum_strip_Ioc_bound hC hm N a q J K l g 1
      (densityLo R G Y (l/g)) (R/(l/g)) B hN ha hq hJ hl hgp
      (Nat.dvd_of_mem_divisors hg') (by decide)
      hB (by simpa only [Nat.mul_one] using hτg g hg')
      (by simpa only [Nat.mul_one] using hτu g hg')
    rw [abs_mul, abs_of_nonneg (hA g)]
    apply (mul_le_mul_of_nonneg_left hrow (hA g)).trans
    rw [Nat.mul_one]
    change A g * (W * ((g : ℝ)/(J : ℝ))^(1/5 : ℝ) / (g : ℝ)) ≤ _
    have hz : (g : ℝ) ≠ 0 := by exact_mod_cast hgp.ne'
    calc
      _ = Z * W * ((g : ℝ)/(J : ℝ))^(1/5 : ℝ) / (l : ℝ) := by
        dsimp [A]; field_simp [hz]
      _ ≤ _ := by gcongr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  have hcard : (T.card : ℝ) ≤ B :=
    (by exact_mod_cast card_filter_le l.divisors _ : (T.card : ℝ) ≤ (l.divisors.card : ℝ)).trans hτl
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ B * ((R : ℝ)*W*((G₀ : ℝ)/(J : ℝ))^(1/5 : ℝ)/(l : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp [W]; ring

private lemma source_weight_sum (N a q J K : ℕ) (hN : 3 ≤ N) :
    ∑ y ∈ sourcePairs N a q J K, |w_fn y|/(prodNat y : ℝ) ≤
      2*(Real.log (N : ℝ))^2 := by
  have h := sum_y_dvd_w_le 1 N (by decide) hN
  simp only [one_dvd, and_true, Nat.cast_one, div_one] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ => by positivity)) h
  obtain ⟨hp, hprod, _⟩ := mem_filter.mp (mem_filter.mp hy).1
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨Icc_subset_Icc_left (by omega : 1 ≤ J+1) h₁,
    Icc_subset_Icc_left (by omega : 1 ≤ J+1) h₂⟩, hprod⟩

theorem pair_bound_of_rows {N a q t J K R G G₀ : ℕ} (hN : 3 ≤ N)
    {E : ℝ} (hE : 0 ≤ E) (F : ℕ → ℕ → ℝ)
    (hrow : ∀ y ∈ sourcePairs N a t J K,
      |∑ x ∈ (sourcePairs N a q J K).filter
          (fun x => pairOK R G G₀ (max q t - min q t) (prodNat x) (prodNat y)),
        w_fn x * F (prodNat x) (prodNat y)| ≤ E/(prodNat y : ℝ)) :
    |pairForm N a q t J K R G G₀ F| ≤ E*(2*(Real.log (N : ℝ))^2) := by
  classical
  let f := fun y : ℕ × ℕ => ∑ x ∈ (sourcePairs N a q J K).filter
    (fun x => pairOK R G G₀ (max q t - min q t) (prodNat x) (prodNat y)),
      w_fn x * F (prodNat x) (prodNat y)
  have hrew : pairForm N a q t J K R G G₀ F = ∑ y ∈ sourcePairs N a t J K, w_fn y * f y := by
    unfold pairForm
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [f]
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hp : pairOK R G G₀ (max q t - min q t) (prodNat x) (prodNat y)
    · rw [ite_eq_left hp, ite_eq_left hp]
      ring
    · rw [ite_eq_right hp, ite_eq_right hp]
  rw [hrew]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y ∈ sourcePairs N a t J K, E * (|w_fn y|/(prodNat y : ℝ)) := by
      apply sum_le_sum
      intro y hy
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hrow y hy) (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (source_weight_sum N a t J K hN) hE

theorem pairForm_swap (N a q t J K R G G₀ : ℕ) (F : ℕ → ℕ → ℝ) :
    pairForm N a q t J K R G G₀ F = pairForm N a t q J K R G G₀ (fun l k => F k l) := by
  unfold pairForm
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [pairOK, Nat.lcm_comm (prodNat y) (prodNat x), Nat.gcd_comm (prodNat y) (prodNat x),
    max_comm t q, min_comm t q, mul_comm (w_fn y) (w_fn x)]

theorem density_pair_bound {C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C * (X : ℝ) ^ (4/5 : ℝ))
    (N a q t J K R G G₀ Y D : ℕ) (I : Finset ℕ)
    (hN : 3 ≤ N) (ha : 0 < a) (hq : 0 < q) (hJ : 0 < J)
    (hR : 0 < R) (hG : 0 < G) (hY : 0 < Y) (hI : I.card ≤ R)
    (hτ : ∀ n : ℕ, 1 ≤ n → n ≤ N → (n.divisors.card : ℝ) ≤ B)
    (hτu : ∀ l ≤ N, ∀ g ∈ l.divisors, ∀ u : ℕ, 1 ≤ u → u ≤ g →
      ((u*(a*q*N)*(l/g)).divisors.card : ℝ) ≤ B) :
    |pairForm N a q t J K R G G₀ (fun k l => F_AA_dens N a q t D k l R Y I)| ≤
      (R : ℝ)*(2*C*B^4*(3+Real.log (N : ℝ))^3*
        ((G₀ : ℝ)/(J : ℝ))^(1/5 : ℝ))*(2*(Real.log (N : ℝ))^2) := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  apply pair_bound_of_rows hN (by positivity)
  intro y hy
  obtain ⟨hl,hlN,hlt⟩ := prod_source hy
  exact density_row_bound hC hB hm N a q t J K R G G₀ Y D (prodNat y) I
    hN ha hq hJ hl hlt hR hG hY hI (hτ _ hl hlN)
    (fun g hg => hτ g (Nat.pos_of_mem_divisors hg) ((Nat.le_of_dvd hl
      (Nat.dvd_of_mem_divisors hg)).trans hlN)) (hτu _ hlN)

end

end GoldbachDenseDivisors
