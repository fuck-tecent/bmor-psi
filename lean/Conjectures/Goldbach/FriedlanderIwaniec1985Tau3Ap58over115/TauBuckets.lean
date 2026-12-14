import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauKLower

/-!
Decomposition of the complete Fourier expression into independent
frequency classes. We use the three gcds and the three signs as labels.
Each nonzero frequency is represented once, with the positive sign at
the midpoint of an even modulus.
-/

noncomputable section

open Finset

namespace Dwork.Tau
namespace CRT

variable {q : ℕ} [NeZero q]

def keys (q : ℕ) : Finset (ℕ × Bool) := q.divisors ×ˢ univ

def length (u : ZMod q) := min u.val (-u).val

def label (u : ZMod q) : ℕ × Bool := ((length u).gcd q, decide ((-u).val < u.val))

def sign (q : ℕ) (b : Bool) : ZMod q := if b then -1 else 1

theorem sign_unit (q : ℕ) (b : Bool) : IsUnit (sign q b) := by
  cases b <;> simp [sign]

def freq (q : ℕ) (i : ℕ × Bool) (r : ℕ) : ZMod q := sign q i.2 * (↑(i.1 * r) : ZMod q)

def row (q : ℕ) [NeZero q] (i : ℕ × Bool) : Finset ℕ :=
  (Icc 1 q).filter fun r =>
    freq q i r ≠ 0 ∧ label (freq q i r) = i ∧ length (freq q i r) = i.1 * r

def cut (i : ℕ × Bool) (f : ZMod q → ℂ) (r : ℕ) : ℂ :=
  if r ∈ row q i then f (freq q i r) else 0

theorem label_mem (u : ZMod q) : label u ∈ keys q := by
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne q⟩,mem_univ _⟩

omit [NeZero q] in
theorem key_dvd {i : ℕ × Bool} (hi : i ∈ keys q) : i.1 ∣ q :=
  (Nat.mem_divisors.mp (mem_product.mp hi).1).1

theorem length_pos {u : ZMod q} (hu : u ≠ 0) : 0 < length u := by
  have hv (v : ZMod q) (hv : v ≠ 0) : 0 < v.val := by
    exact Nat.pos_of_ne_zero (fun he => hv ((ZMod.val_injective q) (by rw [he, ZMod.val_zero])))
  exact lt_min (hv _ hu) (hv _ (neg_ne_zero.mpr hu))

theorem row_label {i : ℕ × Bool} {r : ℕ} (hr : r ∈ row q i) : label (freq q i r) = i :=
  (mem_filter.mp hr).2.2.1

theorem row_gcd {i : ℕ × Bool} {r : ℕ} (hr : r ∈ row q i) : (i.1 * r).gcd q = i.1 := by
  rw [← (mem_filter.mp hr).2.2.2]
  exact congrArg Prod.fst (row_label hr)

theorem reconstruct (u : ZMod q) :
    sign q (label u).2 * (↑(length u) : ZMod q) = u := by
  by_cases h : (-u).val < u.val
  · simp [sign, label, length, h, min_eq_right h.le]
  · simp [sign, label, length, h, min_eq_left (le_of_not_gt h)]

theorem sum_rows (F : ZMod q → ℂ) (hF : F 0 = 0) :
    ∑ u, F u = ∑ i ∈ keys q, ∑ r ∈ row q i, F (freq q i r) := by
  have hsub := sum_fiberwise_of_maps_to (s := univ.erase (0 : ZMod q))
    (g := label) (t := keys q) (fun u _ => label_mem u) F
  rw [sum_erase_eq_sub (mem_univ _), hF, sub_zero] at hsub
  rw [← hsub]
  refine sum_congr rfl fun i hi => ?_
  symm
  have hi0 := Nat.pos_of_dvd_of_pos (key_dvd hi) (NeZero.pos q)
  refine sum_bij (fun r _ => freq q i r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_filter.mp hr).2.1,mem_univ _⟩,row_label hr⟩
  · intro r hr s hs e
    apply Nat.eq_of_mul_eq_mul_left hi0
    rw [← (mem_filter.mp hr).2.2.2, ← (mem_filter.mp hs).2.2.2, e]
  intro u hu
  obtain ⟨hu,hh⟩ := mem_filter.mp hu
  have hu0 := (mem_erase.mp hu).1
  have hd : i.1 ∣ length u := by rw [← hh]; exact Nat.gcd_dvd_left _ _
  let r := length u / i.1
  have hr : i.1 * r = length u := Nat.mul_div_cancel' hd
  have hfreq : freq q i r = u := by
    unfold freq
    rw [hr, ← hh, reconstruct]
  refine ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,hfreq⟩
  · have hpos := length_pos hu0
    have hr' : r ≠ 0 := by intro e; rw [e,mul_zero] at hr; omega
    exact Nat.pos_of_ne_zero hr'
  · exact (Nat.div_le_self _ _).trans ((min_le_left _ _).trans (ZMod.val_lt _).le)
  · rw [hfreq, hr]
    exact ⟨hu0,hh,rfl⟩

theorem mask_cut {i : ℕ × Bool} {M d g : ℕ} (hi : i.1 = d * g)
    (hc : ∀ r : ℕ, (i.1 * r).gcd q = i.1 → r.Coprime M) (f : ZMod q → ℂ) :
    Mask M d g f (cut i f) := by
  intro r _
  by_cases hr : r ∈ row q i
  · obtain ⟨hu,_,he⟩ := (mem_filter.mp hr).2
    refine Or.inr ⟨hc r (row_gcd hr), freq q i r, hu, ?_, ?_⟩
    · rw [← hi]
      exact he
    · simp only [cut, hr, ite_true]
  · exact Or.inl (by simp [cut, hr])

theorem sum_triple (P : ZMod q → ZMod q → ZMod q → ℂ)
    (h : ∀ r s t, r = 0 ∨ s = 0 ∨ t = 0 → P r s t = 0) :
    (∑ r, ∑ s, ∑ t, P r s t) =
    ∑ i ∈ keys q, ∑ j ∈ keys q, ∑ k ∈ keys q,
      ∑ r ∈ row q i, ∑ s ∈ row q j, ∑ t ∈ row q k, P (freq q i r) (freq q j s) (freq q k t) := by
  have h₁ : (∑ r, ∑ s, ∑ t, P r s t) =
      ∑ i ∈ keys q, ∑ r ∈ row q i, ∑ j ∈ keys q, ∑ s ∈ row q j,
        ∑ k ∈ keys q, ∑ t ∈ row q k, P (freq q i r) (freq q j s) (freq q k t) := by
    rw [sum_rows _ (by simp [h])]
    refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
    rw [sum_rows _ (by simp [h])]
    refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
    rw [sum_rows _ (by simp [h])]
  rw [h₁]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs =>
    arg 2; ext r
    rw [sum_comm]
  rw [sum_comm]

theorem sum_cut (i j k : ℕ × Bool) (f g h : ZMod q → ℂ) (P : ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ row q i, ∑ s ∈ row q j, ∑ t ∈ row q k,
      f (freq q i r) * g (freq q j s) * h (freq q k t) * P r s t) =
    (∑ r ∈ Icc 1 q, ∑ s ∈ Icc 1 q, ∑ t ∈ Icc 1 q,
      cut i f r * cut j g s * cut k h t * P r s t) := by
  have sub (i) : row q i ⊆ Icc 1 q := filter_subset _ _
  trans (∑ r ∈ row q i, ∑ s ∈ row q j, ∑ t ∈ row q k,
      cut i f r * cut j g s * cut k h t * P r s t)
  · exact sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun t ht =>
      by simp only [cut, hr, hs, ht, ite_true]
  rw [sum_subset (sub i) (by intro r _ hr; simp [cut, hr])]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_subset (sub j) (by intro s _ hs; simp [cut, hs])]
  refine sum_congr rfl fun s _ => ?_
  exact sum_subset (sub k) (by intro t _ ht; simp [cut, ht])

theorem key_bound {i j k : ℕ × Bool} (hi : i ∈ keys q) (hj : j ∈ keys q) (hk : k ∈ keys q)
    {f g h : ZMod q → ℂ} {B : ℝ} (hB : 0 ≤ B) (hbound : BucketBound q f g h B)
    {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b) :
    ‖∑ r ∈ row q i, ∑ s ∈ row q j, ∑ t ∈ row q k,
      f (freq q i r) * g (freq q j s) * h (freq q k t) *
      (K (freq q i r) (freq q j s) (a * freq q k t) -
       K (freq q i r) (freq q j s) (b * freq q k t))‖ ≤ 2 * B := by
  obtain ⟨d,V,M,g₁,g₂,g₃,hm,W,he,ei,ej,ek,di,dj,dk,ci,cj,ck,hW,hl⟩ :=
    reduce_keys (key_dvd hi) (key_dvd hj) (key_dvd hk)
  let Y (z : ZMod M) := ∑ r ∈ Icc 1 q, ∑ s ∈ Icc 1 q, ∑ t ∈ Icc 1 q,
    cut i f r * cut j g s * cut k h t * K3 (z * (↑(r * s * t) : ZMod M))
  have aux (x : ZMod q) (hx : IsUnit x) :
      ∃ z : ZMod M, IsUnit z ∧
      (∑ r ∈ row q i, ∑ s ∈ row q j, ∑ t ∈ row q k,
        f (freq q i r) * g (freq q j s) * h (freq q k t) *
        K (freq q i r) (freq q j s) (x * freq q k t)) = W * Y z := by
    obtain ⟨z,hz,hz'⟩ := hl _ _ _ (sign_unit q i.2) (sign_unit q j.2)
      (hx.mul (sign_unit q k.2))
    refine ⟨z,hz,?_⟩
    unfold Y
    rw [← sum_cut i j k f g h (fun r s t => K3 (z * (↑(r * s * t) : ZMod M)))]
    simp only [mul_sum]
    refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    unfold freq
    rw [← mul_assoc x, hz' r s t (row_gcd hr) (row_gcd hs) (row_gcd ht)]
    ring
  obtain ⟨z₁,hz₁,e₁⟩ := aux a ha
  obtain ⟨z₂,hz₂,e₂⟩ := aux b hb
  simp only [mul_sub, sum_sub_distrib]
  rw [e₁,e₂]
  by_cases hM : M = 1
  · have hz : z₁ = z₂ := by subst M; exact Subsingleton.elim _ _
    rw [hz,sub_self,norm_zero]
    positivity
  have hq := NeZero.pos q
  have hd : 0 < d := Nat.pos_of_ne_zero (fun hd => by simp [hd] at he; omega)
  have hv : 0 < V := Nat.pos_of_ne_zero (fun hv => by simp [hv] at he; omega)
  have hc := hbound d V M g₁ g₂ g₃ (by have := NeZero.pos M; omega) he hd hv
    (Nat.pos_of_dvd_of_pos di hv) (Nat.pos_of_dvd_of_pos dj hv) (Nat.pos_of_dvd_of_pos dk hv)
    (Nat.le_of_dvd hv di) (Nat.le_of_dvd hv dj) (Nat.le_of_dvd hv dk)
    _ _ _ (mask_cut ei ci f) (mask_cut ej cj g) (mask_cut ek ck h)
  have bd (z : ZMod M) (hz : IsUnit z) : ‖W * Y z‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hW (norm_nonneg _)).trans (hc z hz)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (bd _ hz₁) (bd _ hz₂))

end CRT

open CRT in
theorem norm_K_bucket_bound_three {q : ℕ} [NeZero q] {f g h : ZMod q → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hbound : BucketBound q f g h B)
    {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b) :
    ‖∑ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q,
      f r * g s * h t * (K r s (a * t) - K r s (b * t))‖ ≤
      16 * (q.divisors.card : ℝ) ^ 3 * B := by
  let P := fun r s t => f r * g s * h t * (K r s (a * t) - K r s (b * t))
  have hz (r s t) (he : r = 0 ∨ s = 0 ∨ t = 0) : P r s t = 0 := by
    unfold P
    rw [K_zero_diff r s t he ha hb, sub_self, mul_zero]
  rw [sum_triple P hz]
  refine (norm_sum_le _ _).trans ?_
  trans ∑ _i ∈ keys q, ∑ _j ∈ keys q, ∑ _k ∈ keys q, 2 * B
  · refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
    refine sum_le_sum fun j hj => (norm_sum_le _ _).trans ?_
    exact sum_le_sum fun k hk => key_bound hi hj hk hB hbound ha hb
  · simp only [sum_const, nsmul_eq_mul, keys, card_product, card_univ, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem norm_K_bucket_bound {q : ℕ} [NeZero q] {f g h : ZMod q → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hbound : BucketBound q f g h B)
    {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b) :
    ‖∑ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q,
      f r * g s * h t * (K r s (a * t) - K r s (b * t))‖ ≤
      16 * (q.divisors.card : ℝ) ^ 5 * B := by
  have hd : 1 ≤ (q.divisors.card : ℝ) := by
    have hp : 0 < q.divisors.card := card_pos.mpr ⟨q,
      Nat.mem_divisors.mpr ⟨dvd_rfl,NeZero.ne q⟩⟩
    exact_mod_cast (show 1 ≤ q.divisors.card from hp)
  exact (norm_K_bucket_bound_three hB hbound ha hb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hd (by decide : 3 ≤ 5)) (by norm_num)) hB)

end Dwork.Tau
