import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

namespace Conjectures.Goldbach.DarmonGranville1995DarmonGranvilleReductionFinitenessAux

def rad (n : ℕ) := n.primeFactors.prod id

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

lemma rad_le {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma rad_pow (n : ℕ) {k : ℕ} (hk : k ≠ 0) : rad (n^k) = rad n := by
  unfold rad
  rw [Nat.primeFactors_pow n hk]

lemma rad_mul_le (m n : ℕ) : rad (m*n) ≤ rad m * rad n := by
  have h : rad (m.gcd n) * rad (m*n) = rad m * rad n :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n id
  rw [← h]
  exact Nat.le_mul_of_pos_left _ (rad_pos _)

lemma pairwise {x y z : ℕ} (h : x.Coprime y) (hs : x+y=z) :
    ({x,y,z} : Set ℕ).Pairwise Nat.Coprime := by
  subst z
  have hx := Nat.coprime_self_add_right.mpr h
  have hy := Nat.coprime_add_self_right.mpr h.symm
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | exact h | exact h.symm | exact hx | exact hx.symm |
      exact hy | exact hy.symm

open Filter

/-- If a triple has height at least a constant times N^(d+k), the part
of its radical remaining after a loss of order N^d has exponent at least k. -/
lemma lower
    (abc : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      ({x,y,z} : Set ℕ).Pairwise Nat.Coprime → x+y=z →
      (z:ℝ) < K * (rad (x*y*z):ℝ) ^ (1+δ))
    (d k C D : ℕ) (hk : 0 < k) (hC : 0 < C) (hD : 0 < D)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ x y z R : ℕ, 0 < x → 0 < y →
      x.Coprime y → x+y=z → N^(d+k) ≤ C*z → rad (x*y*z) ≤ D*N^d*R →
      (N:ℝ)^k ≤ (R:ℝ)^(1+ε) := by
  let t := (d:ℝ) + (k:ℝ)/(1+ε)
  have ht : 0 < t := by unfold t; positivity
  have hgap : t < ((d+k:ℕ):ℝ) := by
    unfold t
    rw [Nat.cast_add]
    exact add_lt_add_right (div_lt_self (by positivity) (by linarith)) _
  let δ := (((d+k:ℕ):ℝ) - t) / (2*t)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hexp : 0 < ((d+k:ℕ):ℝ) - t*(1+δ) := by
    have he : 2*t*δ = ((d+k:ℕ):ℝ) - t := by
      unfold δ
      exact mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨K, hK⟩ := abc δ hδ
  have hlim := (tendsto_rpow_atTop hexp).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_ge_atTop ((C:ℝ) * K * (D:ℝ)^(1+δ))))
  refine ⟨max N₀ 1, ?_⟩
  intro N hN x y z R hx hy hxy hs hh hr
  have hN' : (0:ℝ) < N := by exact_mod_cast (le_trans (le_max_right N₀ 1) hN : 1 ≤ N)
  have hz : 0 < z := by omega
  have hub := hK x y z hx hy hz (pairwise hxy hs) hs
  have hKpos : 0 < K :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr hz).trans hub) (by positivity)
  by_contra! hsmall
  have hR : (R:ℝ) ≤ (N:ℝ)^((k:ℝ)/(1+ε)) := by
    rw [div_eq_mul_inv, Real.rpow_natCast_mul hN'.le]
    exact (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by linarith)).mpr hsmall.le
  have hu : (rad (x*y*z):ℝ) ≤ D*(N:ℝ)^t := by
    unfold t
    rw [Real.rpow_add hN', Real.rpow_natCast, ← mul_assoc]
    exact le_trans (show (rad (x*y*z):ℝ) ≤ D*(N:ℝ)^d*R by exact_mod_cast hr)
      (mul_le_mul_of_nonneg_left hR (by positivity))
  have hconst : (C:ℝ)*K*(D:ℝ)^(1+δ) ≤ (N:ℝ)^(((d+k:ℕ):ℝ) - t*(1+δ)) :=
    hN₀ N (le_trans (le_max_left _ _) hN)
  apply lt_irrefl ((N:ℝ)^(d+k))
  calc
    (N:ℝ)^(d+k) ≤ C*(z:ℝ) := by exact_mod_cast hh
    _ < C*(K * (rad (x*y*z):ℝ) ^ (1+δ)) := mul_lt_mul_of_pos_left hub (by positivity)
    _ ≤ C*(K * ((D:ℝ)*(N:ℝ)^t) ^ (1+δ)) := by
      gcongr
    _ = (C:ℝ)*K*(D:ℝ)^(1+δ) * (N:ℝ)^(t*(1+δ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hN'.le]
      ring
    _ ≤ (N:ℝ)^(((d+k:ℕ):ℝ) - t*(1+δ)) * (N:ℝ)^(t*(1+δ)) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (N:ℝ)^(d+k) := by rw [← Real.rpow_add hN', sub_add_cancel, Real.rpow_natCast]

end Conjectures.Goldbach.DarmonGranville1995DarmonGranvilleReductionFinitenessAux

open Conjectures.Goldbach.DarmonGranville1995DarmonGranvilleReductionFinitenessAux

namespace DarmonGranvilleReduction

lemma common_dvd {A B C X Y Z p q r g : ℕ}
    (h : Nat.gcd (Nat.gcd X Y) Z = 1)
    (hu : g ∣ A*X^p) (hv : g ∣ B*Y^q) (hw : g ∣ C*Z^r) :
    g ∣ A*B*C := by
  have hpow : (Nat.gcd (X^p) (Y^q)).Coprime (Z^r) := by
    apply Nat.coprime_of_dvd'
    intro l hl hxy hz
    have hx := hl.dvd_of_dvd_pow (hxy.trans (Nat.gcd_dvd_left _ _))
    have hy := hl.dvd_of_dvd_pow (hxy.trans (Nat.gcd_dvd_right _ _))
    rw [← h]
    exact Nat.dvd_gcd (Nat.dvd_gcd hx hy) (hl.dvd_of_dvd_pow hz)
  have hu' : g ∣ A*B*C*X^p := by
    rw [show A*B*C*X^p = A*X^p*(B*C) by ring]
    exact dvd_mul_of_dvd_left hu _
  have hv' : g ∣ A*B*C*Y^q := by
    rw [show A*B*C*Y^q = B*Y^q*(A*C) by ring]
    exact dvd_mul_of_dvd_left hv _
  have hw' : g ∣ A*B*C*Z^r := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hw _
  have hg := Nat.dvd_gcd (Nat.dvd_gcd hu' hv') hw'
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hpow.gcd_eq_one, mul_one] at hg
  exact hg

lemma rad_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) : rad m ≤ rad n := by
  unfold rad
  exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn.ne')
    (fun _ hp _ => Nat.pos_of_mem_primeFactors hp)

lemma primitive_triple {u v w D H R : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u+v=w)
    (hH : H ≤ w) (hD : 0 < D)
    (hg : ∀ g, g ∣ u → g ∣ v → g ∣ w → g ∣ D)
    (hr : rad (u*v*w) ≤ D*R) :
    ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ i.Coprime j ∧ i+j=k ∧
      H ≤ D*k ∧ rad (i*j*k) ≤ D*R := by
  let g := Nat.gcd u v
  have hgu : g ∣ u := Nat.gcd_dvd_left u v
  have hgv : g ∣ v := Nat.gcd_dvd_right u v
  have hgw : g ∣ w := h ▸ dvd_add hgu hgv
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hw : 0 < w := by omega
  refine ⟨u/g, v/g, w/g, Nat.div_pos (Nat.le_of_dvd hu hgu) hgp,
    Nat.div_pos (Nat.le_of_dvd hv hgv) hgp, Nat.coprime_div_gcd_div_gcd hgp, ?_, ?_, ?_⟩
  · rw [← Nat.add_div_of_dvd_left hgv, h]
  · calc
      H ≤ w := hH
      _ = g*(w/g) := (Nat.mul_div_cancel' hgw).symm
      _ ≤ D*(w/g) := Nat.mul_le_mul_right _ (Nat.le_of_dvd hD (hg g hgu hgv hgw))
  · exact (rad_mono (mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hgu)
      (Nat.div_dvd_of_dvd hgv)) (Nat.div_dvd_of_dvd hgw)) (by positivity)).trans hr

lemma sum_cases {a b c : ℤ} (h : a+b=c) :
    a.natAbs + b.natAbs = c.natAbs ∨
    a.natAbs + c.natAbs = b.natAbs ∨
    b.natAbs + c.natAbs = a.natAbs := by omega

lemma prepare_triple {u v w D H R : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : u+v=w ∨ u+w=v ∨ v+w=u)
    (hH : H = max (max u v) w) (hD : 0 < D)
    (hg : ∀ g, g ∣ u → g ∣ v → g ∣ w → g ∣ D)
    (hr : rad (u*v*w) ≤ D*R) :
    ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ i.Coprime j ∧ i+j=k ∧
      H ≤ D*k ∧ rad (i*j*k) ≤ D*R := by
  rcases h with h | h | h
  · exact primitive_triple hu hv h (by omega) hD hg hr
  · apply primitive_triple hu hw h (by omega) hD (fun g h₁ h₂ h₃ => hg g h₁ h₃ h₂)
    rwa [show u*w*v=u*v*w by ring]
  · apply primitive_triple hv hw h (by omega) hD (fun g h₁ h₂ h₃ => hg g h₃ h₁ h₂)
    rwa [show v*w*u=u*v*w by ring]

lemma root_bound {X p H : ℕ} (hp : 0 < p) (h : X^p ≤ H) :
    (X:ℝ) ≤ (H:ℝ)^(1/(p:ℝ)) := by
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast h

end DarmonGranvilleReduction

open DarmonGranvilleReduction

theorem Conjectures.Goldbach.DarmonGranville1995GeneralizedFermatFiniteness : (letI := Classical.propDecidable;
∀ (A B C : ℤ) (p q r : ℕ), A ≠ 0 → B ≠ 0 → C ≠ 0 →
  2 ≤ p → 2 ≤ q → 2 ≤ r →
  (1 : ℚ) / (p : ℚ) + (1 : ℚ) / (q : ℚ) + (1 : ℚ) / (r : ℚ) < 1 →
  Set.Finite {t : ℤ × ℤ × ℤ |
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
    Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs = 1 ∧
    A * t.1 ^ p + B * t.2.1 ^ q = C * t.2.2 ^ r}) := by
  have abc := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
  intro A B C p q r hA hB hC hp hq hr ht
  have hp' : 0 < p := by omega
  have hq' : 0 < q := by omega
  have hr' : 0 < r := by omega
  let t := 1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ)
  have hlt : t < 1 := by
    unfold t
    have hrat := (Rat.cast_lt (K := ℝ)).mpr ht
    push_cast at hrat
    exact hrat
  have htpos : 0 < t := by unfold t; positivity
  let ε := (1-t)/(2*t)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have htε : 0 < 1-t*(1+ε) := by
    have he : 2*t*ε = 1-t := by
      unfold ε
      exact mul_div_cancel₀ _ (by positivity)
    linarith
  let D := A.natAbs * B.natAbs * C.natAbs
  have ha := Int.natAbs_pos.mpr hA
  have hb := Int.natAbs_pos.mpr hB
  have hc := Int.natAbs_pos.mpr hC
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨N₀,hN₀⟩ := lower abc 0 1 D D (by decide) hD hD ε hε
  have hlim := (tendsto_rpow_atTop htε).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_gt_atTop 1))
  let B₀ : ℤ := ↑(max N₀ M)
  refine (Set.finite_Icc (-B₀,-B₀,-B₀) (B₀,B₀,B₀)).subset ?_
  rintro ⟨x,y,z⟩ ⟨hx,hy,hz,hg,heq⟩
  change Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 at hg
  change A*x^p+B*y^q=C*z^r at heq
  have hx' := Int.natAbs_pos.mpr hx
  have hy' := Int.natAbs_pos.mpr hy
  have hz' := Int.natAbs_pos.mpr hz
  let u := A.natAbs*x.natAbs^p
  let v := B.natAbs*y.natAbs^q
  let w := C.natAbs*z.natAbs^r
  let H := max (max u v) w
  let R := x.natAbs*y.natAbs*z.natAbs
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := by unfold w; positivity
  have hsum : u+v=w ∨ u+w=v ∨ v+w=u := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using sum_cases heq
  have hrad : rad (u*v*w) ≤ D*R := by
    rw [show u*v*w = D*(x.natAbs^p*y.natAbs^q*z.natAbs^r) by unfold u v w D; ring]
    refine (rad_mul_le _ _).trans (Nat.mul_le_mul (rad_le hD) ?_)
    refine (rad_mul_le _ _).trans (Nat.mul_le_mul ((rad_mul_le _ _).trans ?_) ?_)
    · rw [rad_pow _ hp'.ne', rad_pow _ hq'.ne']
      exact Nat.mul_le_mul (rad_le hx') (rad_le hy')
    · rw [rad_pow _ hr'.ne']
      exact rad_le hz'
  obtain ⟨i,j,k,hi,hj,hij,hs,hH,hR⟩ := prepare_triple hu hv hw hsum (H := H) rfl hD
    (fun g h₁ h₂ h₃ => common_dvd hg h₁ h₂ h₃) hrad
  have hxH := (Nat.le_mul_of_pos_left (x.natAbs^p) ha).trans
    (show u ≤ H by unfold H; omega)
  have hyH := (Nat.le_mul_of_pos_left (y.natAbs^q) hb).trans
    (show v ≤ H by unfold H; omega)
  have hzH := (Nat.le_mul_of_pos_left (z.natAbs^r) hc).trans
    (show w ≤ H by unfold H; omega)
  have hHp : (0:ℝ) < H := Nat.cast_pos.mpr (by unfold H; omega)
  have hbound : H ≤ max N₀ M := by
    by_contra! h
    have h₁ : (H:ℝ) ≤ (R:ℝ)^(1+ε) := by
      simpa only [pow_one] using hN₀ H (by omega) i j k R hi hj hij hs
        (by simpa only [zero_add, pow_one] using hH) (by simpa only [pow_zero, mul_one] using hR)
    have h₂ : (R:ℝ) ≤ (H:ℝ)^t := by
      unfold R t
      rw [Nat.cast_mul, Nat.cast_mul, Real.rpow_add hHp, Real.rpow_add hHp]
      exact mul_le_mul (mul_le_mul (root_bound hp' hxH) (root_bound hq' hyH)
        (by positivity) (by positivity)) (root_bound hr' hzH) (by positivity) (by positivity)
    have h₃ : 1 < (H:ℝ)^(1-t*(1+ε)) := hM H (by omega)
    rw [Real.rpow_sub hHp, Real.rpow_one, Real.rpow_mul hHp.le,
      one_lt_div (by positivity)] at h₃
    exact h₃.not_ge (h₁.trans (Real.rpow_le_rpow (by positivity) h₂ (by positivity)))
  have hbX := ((Nat.le_pow hp').trans hxH).trans hbound
  have hbY := ((Nat.le_pow hq').trans hyH).trans hbound
  have hbZ := ((Nat.le_pow hr').trans hzH).trans hbound
  change ((-B₀ ≤ x) ∧ (-B₀ ≤ y) ∧ (-B₀ ≤ z)) ∧ ((x ≤ B₀) ∧ (y ≤ B₀) ∧ (z ≤ B₀))
  unfold B₀
  omega
