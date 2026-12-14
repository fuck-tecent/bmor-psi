import Conjectures.Goldbach.OaildGoldRough.FI.FracEnergy
import Conjectures.Goldbach.OaildGoldRough.FI.FracDyadDef

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracDyad.lean, Apache-2.0. -/

/-!
# Averaging a short reciprocal moment over the modulus

The vanishing integer numerator is counted after reducing all fractions.
Inside a common divisor interval [G, 2G), each reduced entry has at most
2G lifts. The product of these multiplicities cancels the decrease in
the sizes of the reduced numerator and denominator boxes. Every nonzero
numerator can contribute only at moduli dividing its absolute value.
-/

noncomputable section
namespace FIGold
open Finset

namespace FracDyad

private def factor (a : ℤ × ℕ) : ℕ := a.1.natAbs.gcd a.2

private def red (a : ℤ × ℕ) : ℤ × ℕ := (a.1 / (factor a : ℤ), a.2 / factor a)

private lemma factor_num (a : ℤ × ℕ) : (factor a : ℤ) ∣ a.1 :=
  Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)

private lemma num_mul (a : ℤ × ℕ) : (red a).1 * (factor a : ℤ) = a.1 :=
  Int.ediv_mul_cancel (factor_num a)

private lemma den_mul (a : ℤ × ℕ) : (red a).2 * factor a = a.2 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

private lemma lift_inj {a b : ℤ × ℕ} (h : red a = red b) (hg : factor a = factor b) : a = b := by
  apply Prod.ext
  · rw [← num_mul a, h, hg, num_mul b]
  · rw [← den_mul a, h, hg, den_mul b]

private lemma den_pos {a : ℤ × ℕ} (ha : 0 < a.2) : 0 < (red a).2 := by
  by_contra! h
  have heq := den_mul a
  rw [Nat.eq_zero_of_le_zero h, zero_mul] at heq
  exact ha.ne heq

private lemma value_red {a : ℤ × ℕ} (ha : 0 < a.2) :
    ((red a).1 : ℚ) / (red a).2 = (a.1 : ℚ) / a.2 := by
  have h := den_pos ha
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have heq : (red a).1 * (a.2 : ℤ) = a.1 * ((red a).2 : ℤ) := by
    calc
      _ = (red a).1 * ((red a).2 * (factor a : ℤ)) := by rw [← Nat.cast_mul, den_mul]
      _ = (red a).1 * factor a * ((red a).2 : ℤ) := by ring
      _ = _ := by rw [num_mul]
  exact_mod_cast heq

private lemma red_bounds {a : ℤ × ℕ} {G R B : ℕ} (hG : 0 < G) (hd : 0 < a.2)
    (hr : a.2 ≤ 2*R) (hb : a.1.natAbs ≤ B) (hg : G ≤ factor a) :
    0 < (red a).2 ∧ (red a).2 ≤ 2*R/G ∧ (red a).1.natAbs ≤ B/G ∧
      (red a).1.natAbs.Coprime (red a).2 := by
  refine ⟨den_pos hd, (Nat.div_le_div_left hg hG).trans (Nat.div_le_div_right hr), ?_⟩
  have habs : (red a).1.natAbs = a.1.natAbs / factor a := by
    dsimp only [red]
    rw [Int.natAbs_ediv_of_dvd (factor_num a), Int.natAbs_natCast]
  rw [habs]
  exact ⟨(Nat.div_le_div_left hg hG).trans (Nat.div_le_div_right hb),
    Nat.coprime_div_gcd_div_gcd (hG.trans_le hg)⟩

private lemma root_reduced {k : ℕ} (t : Fin k → ℤ × ℕ)
    (ht : ∀ i, 0 < (t i).2) (hdet : fracDet t = 0) :
    ∑ i, ((red (t i)).1 : ℚ) / (red (t i)).2 = 0 := by
  have hpos : (∏ j, ((t j).2 : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (ht j).ne'
  apply mul_right_cancel₀ hpos
  rw [sum_mul, zero_mul]
  calc
    _ = ∑ i, ((t i).1 : ℚ) * ∏ j ∈ univ.erase i, ((t j).2 : ℚ) := by
      refine sum_congr rfl fun i _ => ?_
      have hne : ((t i).2 : ℚ) ≠ 0 := by exact_mod_cast (ht i).ne'
      rw [value_red (ht i), ← mul_prod_erase _ (fun j => ((t j).2 : ℚ)) (mem_univ i),
        ← mul_assoc, div_mul_cancel₀ _ hne]
    _ = (fracDet t : ℚ) := by unfold fracDet; push_cast; rfl
    _ = 0 := by rw [hdet, Int.cast_zero]

/-- Record all common factors in addition to the reduced tuple. -/
private lemma count_lifts {k G : ℕ} {V : Finset (ℤ × ℕ)}
    (hV : ∀ a ∈ V, 0 < a.2 ∧ factor a < 2*G) :
    ((Fintype.piFinset (fun _ : Fin k => V)).filter (fun t => fracDet t = 0)).card ≤
      ((Fintype.piFinset (fun _ : Fin k => V.image red)).filter
        (fun t => ∑ i, ((t i).1 : ℚ) / (t i).2 = 0)).card * (2*G)^k := by
  let W := Fintype.piFinset (fun _ : Fin k => range (2*G))
  have hW : W.card = (2*G)^k := by
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
  rw [← hW, ← card_product]
  refine card_le_card_of_injOn (fun t => ((fun i => red (t i)), fun i => factor (t i))) ?_ ?_
  · intro t ht
    obtain ⟨htV, hdet⟩ := mem_filter.mp ht
    have hm : ∀ i, t i ∈ V := Fintype.mem_piFinset.mp htV
    exact mem_product.mpr ⟨mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem red (hm i)),
        root_reduced t (fun i => (hV _ (hm i)).1) hdet⟩,
      Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (hV _ (hm i)).2)⟩
  · intro t _ u _ heq
    funext i
    exact lift_inj (congrFun (congrArg Prod.fst heq) i)
      (congrFun (congrArg Prod.snd heq) i)

private lemma den_sq {X R : ℕ} (hX : 2 ≤ X) (hR : R ≤ X) : 2*R ≤ X^2 := by
  rw [sq]
  exact Nat.mul_le_mul hX hR

private lemma det_size {X R B k : ℕ} {A : ℤ} (hX : 2 ≤ X) (hR : R ≤ X)
    (hB : B ≤ R) (hk : k ≤ 6) (hAX : A.natAbs ≤ X^4)
    (t : Fin k → ℤ × ℕ) (ht : ∀ i, (t i).2 ≤ 2*R ∧ (t i).1.natAbs ≤ B) :
    (A * fracDet t).natAbs ≤ X^128 := by
  have hx : 0 < X := by omega
  have hk' : k ≤ X^3 := hk.trans ((by decide : 6 ≤ (2:ℕ)^3).trans
    (Nat.pow_le_pow_left hX _))
  have hprod (i : Fin k) : (∏ j ∈ univ.erase i, ((t j).2 : ℤ)).natAbs ≤ (X^2)^6 := by
    rw [← Nat.cast_prod, Int.natAbs_natCast]
    calc
      _ ≤ ∏ _j ∈ univ.erase i, X^2 := prod_le_prod fun j _ => (ht j).1.trans (den_sq hX hR)
      _ = (X^2)^((univ.erase i).card) := by rw [prod_const]
      _ ≤ _ := Nat.pow_le_pow_right (pow_pos hx 2) (by
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega)
  have hdet : (fracDet t).natAbs ≤ X^3 * (X * (X^2)^6) := by
    unfold fracDet
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin k, X * (X^2)^6 := by
        apply sum_le_sum
        intro i _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul ((ht i).2.trans (hB.trans hR)) (hprod i)
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hk'
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul hAX hdet).trans
    ((show X^4 * (X^3 * (X * (X^2)^6)) = X^20 by ring).le.trans
      (Nat.pow_le_pow_right hx (by decide)))

private lemma card_V {R B : ℕ} (V : Finset (ℤ × ℕ))
    (hV : ∀ a ∈ V, 0 < a.2 ∧ a.2 ≤ 2*R ∧ 0 < a.1.natAbs ∧ a.1.natAbs ≤ B) :
    V.card ≤ 4*R*B := by
  let T := (Icc (-(B : ℤ)) B).erase 0
  have ht : T.card = 2*B := by
    rw [card_erase_of_mem (show (0 : ℤ) ∈ Icc (-(B : ℤ)) B by simp), Int.card_Icc]
    omega
  have hsub : V ⊆ T ×ˢ Ioc 0 (2*R) := by
    intro a ha
    obtain ⟨hr, hr', hb, hb'⟩ := hV _ ha
    exact mem_product.mpr ⟨mem_erase.mpr
      ⟨Int.natAbs_pos.mp hb, mem_Icc.mpr ⟨by omega, by omega⟩⟩, mem_Ioc.mpr ⟨hr, hr'⟩⟩
  exact (card_le_card hsub).trans_eq (by rw [card_product, ht, Nat.card_Ioc, Nat.sub_zero]; ring)

/-- Interchange the modulus and tuple sums. Any tuple with a nonzero
numerator contributes only at divisors of that integer. -/
private lemma swap {k X τ : ℕ} {A : ℤ} (hA : A ≠ 0)
    (hτ : ∀ n : ℕ, 0 < n → n ≤ X^128 → n.divisors.card ≤ τ)
    (T : Finset (Fin k → ℤ × ℕ)) (ht : ∀ t ∈ T, (A * fracDet t).natAbs ≤ X^128)
    (C : Finset ℕ) :
    ∑ c ∈ C, (T.filter (fun t => (c : ℤ) ∣ A * fracDet t)).card ≤
      C.card * (T.filter (fun t => fracDet t = 0)).card + T.card * τ := by
  have hsum : ∑ c ∈ C, (T.filter (fun t => (c : ℤ) ∣ A * fracDet t)).card =
      ∑ t ∈ T, (C.filter (fun c : ℕ => (c : ℤ) ∣ A * fracDet t)).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [hsum]
  calc
    _ ≤ ∑ t ∈ T, ((if fracDet t = 0 then C.card else 0) + τ) := by
      refine sum_le_sum fun t ht' => ?_
      by_cases hd : fracDet t = 0
      · simp only [hd, ↓reduceIte]
        exact (card_filter_le C _).trans (Nat.le_add_right _ _)
      · simp only [hd, ↓reduceIte, zero_add]
        have hn := Int.natAbs_pos.mpr (mul_ne_zero hA hd)
        refine (card_le_card ?_).trans (hτ _ hn (ht _ ht'))
        intro c hc
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp hc).2, hn.ne'⟩
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
        Nat.mul_comm C.card]

private lemma scale_bound {G R B : ℕ} :
    ((↑(2*R/G) : ℝ) * ↑(B/G)) * (↑(2*G) : ℝ)^2 ≤ 8 * (R:ℝ) * B := by
  have h : (2*R/G * (B/G)) * (2*G)^2 ≤ 8*R*B := by
    calc
      _ = 4 * ((2*R/G) * G) * ((B/G) * G) := by ring
      _ ≤ 4 * (2*R) * B := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  exact_mod_cast h

private lemma rescale {X G R B m τ : ℕ}
    (hD : 0 < 2*R/G) (hD' : (2*R/G)^m ≤ X^128) :
    ((3 * (τ:ℝ))^(2*m) * ((↑(2*R/G) : ℝ) * ↑(B/G))^m *
      (1 + Real.log (((2*R/G)^m:ℕ):ℝ))) * (↑(2*G):ℝ)^(2*m) ≤
    (3 * (τ:ℝ))^(2*m) * (8 * (R:ℝ) * B)^m * (1 + Real.log ((X^128:ℕ):ℝ)) := by
  have hlo : (1:ℝ) ≤ (((2*R/G)^m:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow m _ hD
  have hnn := Real.log_nonneg hlo
  have hlog := Real.log_le_log (zero_lt_one.trans_le hlo) (Nat.cast_le.mpr hD')
  calc
    _ = (3 * (τ:ℝ))^(2*m) *
        (((↑(2*R/G) : ℝ) * ↑(B/G)) * (↑(2*G):ℝ)^2)^m *
        (1 + Real.log (((2*R/G)^m:ℕ):ℝ)) := by
      simp only [mul_pow, pow_mul]
      ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scale_bound m) (by positivity))
      (add_le_add_right hlog 1) (by positivity) (by positivity)

end FracDyad

open FracDyad

theorem frac_average {X R B G m τ : ℕ} {A : ℤ}
    (hX : 2 ≤ X) (hR : R ≤ X) (hB : B ≤ R) (hG : 0 < G) (hm0 : 0 < m) (hm : m ≤ 3)
    (hA : A ≠ 0) (hAX : A.natAbs ≤ X^4)
    (hτ : ∀ n : ℕ, 0 < n → n ≤ X^128 → n.divisors.card ≤ τ)
    (V : Finset (ℤ × ℕ))
    (hV : ∀ a ∈ V, 0 < a.2 ∧ a.2 ≤ 2*R ∧ 0 < a.1.natAbs ∧ a.1.natAbs ≤ B ∧
      G ≤ a.1.natAbs.gcd a.2 ∧ a.1.natAbs.gcd a.2 < 2*G)
    (C : Finset ℕ) (_hC : ∀ c ∈ C, 0 < c) :
    (∑ c ∈ C, (((Fintype.piFinset (fun _ : Fin (2*m) => V)).filter
      (fun t => (c : ℤ) ∣ A * fracDet t)).card : ℝ)) ≤
    (C.card:ℝ) * ((3 * (τ:ℝ))^(2*m) * (8 * (R:ℝ) * B)^m *
      (1 + Real.log ((X^128:ℕ):ℝ))) + (4 * (R:ℝ) * B)^(2*m) * (τ:ℝ) := by
  let T := Fintype.piFinset (fun _ : Fin (2*m) => V)
  have hx : 0 < X := by omega
  have hv0 : V.card ≤ 4*R*B := card_V V (by
    intro a ha
    obtain ⟨hr, hr', hb, hb', _⟩ := hV a ha
    exact ⟨hr, hr', hb, hb'⟩)
  have htotal : (T.card:ℝ) ≤ (4 * (R:ℝ) * B)^(2*m) := by
    unfold T
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.pow_le_pow_left hv0 (2*m)
  have hdet : ∀ t ∈ T, (A * fracDet t).natAbs ≤ X^128 := by
    intro t ht
    refine det_size hX hR hB (by omega) hAX t ?_
    intro i
    have hi := hV _ (Fintype.mem_piFinset.mp ht i)
    exact ⟨hi.2.1, hi.2.2.2.1⟩
  have hsmall : (((T.filter (fun t => fracDet t = 0)).card) : ℝ) ≤
      (3 * (τ:ℝ))^(2*m) * (8 * (R:ℝ) * B)^m * (1 + Real.log ((X^128:ℕ):ℝ)) := by
    by_cases hempty : V.Nonempty
    case neg =>
      have hT : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        exact hempty ⟨_, Fintype.mem_piFinset.mp ht ⟨0, by omega⟩⟩
      rw [hT, filter_empty, card_empty, Nat.cast_zero]
      have hlog := Real.log_nonneg
        (show (1 : ℝ) ≤ ((X^128:ℕ):ℝ) by exact_mod_cast Nat.one_le_pow 128 _ hx)
      positivity
    have hBG : 0 < B/G := by
      obtain ⟨a, ha⟩ := hempty
      obtain ⟨_, _, hb, hb', hg, _⟩ := hV a ha
      exact Nat.div_pos (hg.trans ((Nat.le_of_dvd hb (Nat.gcd_dvd_left _ _)).trans hb')) hG
    have hBD : B/G ≤ 2*R/G := Nat.div_le_div_right (by omega)
    have hD' : (2*R/G)^m ≤ X^128 := by
      calc
        _ ≤ (X^2)^m := Nat.pow_le_pow_left ((Nat.div_le_self _ _).trans (den_sq hX hR)) m
        _ = X^(2*m) := (pow_mul _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right hx (by omega)
    have hred := frac_energy (m := m) hBG hBD
      (fun n hn hn' => hτ n hn (hn'.trans hD')) (V.image red) (by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
        obtain ⟨hr, hr', _, hb', hg, _⟩ := hV a ha
        exact red_bounds hG hr hr' hb' hg)
    have hlift := count_lifts (k := 2*m) (G := G) (V := V) (by
      intro a ha
      obtain ⟨hr, _, _, _, _, hg'⟩ := hV a ha
      exact ⟨hr, hg'⟩)
    have hcast := (Nat.cast_le (α := ℝ)).mpr hlift
    rw [Nat.cast_mul, Nat.cast_pow] at hcast
    exact hcast.trans ((mul_le_mul_of_nonneg_right hred (by positivity)).trans
      (rescale (hBG.trans_le hBD) hD'))
  have hs := (Nat.cast_le (α := ℝ)).mpr (swap hA hτ T hdet C)
  rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hs
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right htotal (Nat.cast_nonneg _)))

end FIGold
