import Mathlib
import Conjectures.Goldbach.Halasz1968ComplexMultiplicativeMeanValueZero

namespace ATwist
open Finset
open scoped Classical

theorem split_exists {d : ℕ} (hd : 0 < d) (n : ℕ) (hn : 0 < n) :
    ∃ w m : ℕ, w ∈ Nat.factoredNumbers d.primeFactors ∧ m.Coprime d ∧ w*m = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n.Coprime d
    · exact ⟨1,n,Nat.mem_factoredNumbers'.mpr (fun p hp h => (hp.not_dvd_one h).elim),h,one_mul _⟩
    obtain ⟨p,hp,⟨k,rfl⟩,hdp⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    obtain ⟨w,m,hw,hm,rfl⟩ := ih k (by nlinarith [hp.two_le]) hk
    refine ⟨p*w,m,Nat.mem_factoredNumbers'.mpr ?_,hm,mul_assoc _ _ _⟩
    intro q hq hdiv
    rcases hq.dvd_mul.mp hdiv with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
      exact Nat.mem_primeFactors.mpr ⟨hp,hdp,hd.ne'⟩
    exact Nat.mem_factoredNumbers'.mp hw q hq h

theorem split_coprime {d w m : ℕ} (hw : w ∈ Nat.factoredNumbers d.primeFactors)
    (hm : m.Coprime d) : w.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hpw hpm
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm
    (Nat.dvd_of_mem_primeFactors (Nat.mem_factoredNumbers'.mp hw p hp hpw)) hm

noncomputable def pieces (d X : ℕ) := (Icc 1 X).filter (· ∈ Nat.factoredNumbers d.primeFactors)

theorem piece_mass {d : ℕ} (hd : 0 < d) (X : ℕ) :
    ∑ w ∈ pieces d X, (Real.sqrt w)⁻¹ ≤ (d:ℝ)^2 := by
  let F : ℕ → ℝ := fun n => (Real.sqrt n)⁻¹
  have hmul : ∀ {m n : ℕ}, m.Coprime n → F (m*n) = F m * F n := by
    intro m n _
    simp [F,Real.sqrt_mul,mul_comm]
  have hp (p : ℕ) (h : p.Prime) : (Real.sqrt p)⁻¹ ≤ 3/4 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p),Real.sqrt_nonneg (p:ℝ)]
  have he (p : ℕ) (n : ℕ) : F (p^n) = ((Real.sqrt p)⁻¹)^n := by
    induction n with
    | zero => simp [F]
    | succ n ih => rw [pow_succ,pow_succ,show F (p^n*p) = F (p^n)*F p by simp [F,Real.sqrt_mul,mul_comm],ih]
  have hs (p : ℕ) (h : p.Prime) : Summable (fun n : ℕ => ‖F (p^n)‖) := by
    simp_rw [he]
    exact (summable_geometric_of_lt_one (by positivity) (show (Real.sqrt p)⁻¹ < 1 by linarith [hp p h])).norm
  have ht := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := F) (by simp [F]) hmul (fun {p} h => hs p h) d.primeFactors).2
  have hi := (hasSum_subtype_iff_indicator (f := F) (s := Nat.factoredNumbers d.primeFactors)).mp ht
  calc
    _ = ∑ w ∈ pieces d X, (Nat.factoredNumbers d.primeFactors).indicator F w := by
      exact sum_congr rfl fun w hw => (Set.indicator_of_mem (mem_filter.mp hw).2 F).symm
    _ ≤ ∏ p ∈ d.primeFactors with p.Prime, ∑' n : ℕ, F (p^n) :=
      (hi.summable.sum_le_tsum _ (fun n _ => Set.indicator_nonneg (fun i _ => by unfold F; positivity) n)).trans_eq hi.tsum_eq
    _ ≤ ∏ p ∈ d.primeFactors, (p:ℝ)^2 := by
      rw [filter_true_of_mem (fun p h => Nat.prime_of_mem_primeFactors h)]
      apply prod_le_prod₀
      · intro p _
        exact tsum_nonneg fun n => by unfold F; positivity
      intro p h
      have hpr := Nat.prime_of_mem_primeFactors h
      have ht := hp p hpr
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
      simp_rw [he]
      rw [tsum_geometric_of_lt_one (by positivity) (by linarith : (Real.sqrt p)⁻¹ < 1)]
      apply le_trans _ (show (4:ℝ) ≤ (p:ℝ)^2 by nlinarith)
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    _ ≤ _ := by
      rw [prod_pow, ← Nat.cast_prod]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_of_dvd hd d.prod_primeFactors_dvd) _

theorem split_sum {d : ℕ} (hd : 0 < d) (X : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Icc 1 X, f n) =
    ∑ w ∈ pieces d X, ∑ m ∈ (Icc 1 (X/w)).filter (fun m => m.Coprime d), f (w*m) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨w,m⟩ hx
    simp only [mem_sigma,pieces,mem_filter,mem_Icc] at hx
    exact mem_Icc.mpr ⟨Nat.mul_pos hx.1.1.1 hx.2.1.1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hx.1.1.1).mp hx.2.1.2⟩
  · rintro ⟨w,m⟩ hx ⟨v,n⟩ hy he
    simp only [mem_sigma,pieces,mem_filter,mem_Icc] at hx hy
    change w*m = v*n at he
    have hwv : w ∣ v := (split_coprime hx.1.2 hy.2.2).dvd_of_dvd_mul_right (he ▸ dvd_mul_right w m)
    have hvw : v ∣ w := (split_coprime hy.1.2 hx.2.2).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right v n)
    obtain rfl := Nat.dvd_antisymm hwv hvw
    obtain rfl := Nat.eq_of_mul_eq_mul_left hx.1.1.1 he
    rfl
  · intro n hn
    obtain ⟨hn1,hnX⟩ := mem_Icc.mp hn
    obtain ⟨w,m,hw,hm,rfl⟩ := split_exists hd n hn1
    have hw1 := Nat.pos_of_mul_pos_right hn1
    have hm1 := Nat.pos_of_mul_pos_left hn1
    refine ⟨⟨w,m⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hw1,?_⟩,hw⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1,?_⟩,hm⟩⟩,rfl⟩
    · exact (Nat.le_mul_of_pos_right w hm1).trans hnX
    · exact (Nat.le_div_iff_mul_le hw1).mpr (by rwa [mul_comm])

theorem unit_sum {d : ℕ} [NeZero d] (N : ℕ) (a : ZMod d) (f : ℕ → ℂ) (R : ℝ)
    (hR : 0 ≤ R)
    (hb : ∀ χ : DirichletCharacter ℂ d, ‖∑ n ∈ Icc 1 N, f n * χ n‖ ≤ R) :
    ‖∑ n ∈ ((Icc 1 N).filter (fun n => n.Coprime d)).filter
      (fun n : ℕ => (n : ZMod d) = a), f n‖ ≤ R := by
  by_cases ha : IsUnit a
  · have eq : ((Icc 1 N).filter (fun n => n.Coprime d)).filter
        (fun n : ℕ => (n : ZMod d) = a) = (Icc 1 N).filter (fun n : ℕ => a = (n : ZMod d)) := by
      ext n
      simp only [mem_filter, ← ZMod.isUnit_iff_coprime]
      grind
    rw [eq]
    have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
    apply le_of_mul_le_mul_left _ ht
    rw [← Complex.norm_natCast, ← norm_mul, sum_filter, mul_sum]
    calc
      _ = ‖∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * ∑ n ∈ Icc 1 N, f n * χ n‖ := by
        simp_rw [mul_sum]
        rw [sum_comm (s := univ)]
        congr 1
        apply sum_congr rfl
        intro n _
        rw [show (∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * (f n * χ n)) =
          (∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * χ n) * f n from by
            rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
        split <;> simp
      _ ≤ ∑ _χ : DirichletCharacter ℂ d, R := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
        rw [norm_mul]
        exact (mul_le_mul (χ.norm_le_one _) (hb χ) (norm_nonneg _) zero_le_one).trans_eq (one_mul R)
      _ = _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,Complex.norm_natCast]
  · apply le_trans _ hR
    rw [sum_eq_zero, norm_zero]
    intro n hn
    obtain ⟨hnc, rfl⟩ := mem_filter.mp hn
    exact (ha ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp hnc).2)).elim

theorem piece_sum {d : ℕ} [NeZero d] (N w u : ℕ) (f : ℕ → ℂ) (R : ℝ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ m n, Nat.Coprime m n → f (m*n) = f m * f n)
    (hw : w ∈ Nat.factoredNumbers d.primeFactors) (hR : 0 ≤ R)
    (hb : ∀ χ : DirichletCharacter ℂ d, ‖∑ n ∈ Icc 1 N, f n * χ n‖ ≤ R) :
    ‖∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime d),
      (if ((w*m:ℕ) : ZMod d) = u then f (w*m) else 0)‖ ≤ d*R := by
  rw [← sum_fiberwise _ (fun n : ℕ => (n : ZMod d))]
  apply (norm_sum_le _ _).trans
  rw [show (d:ℝ)*R = ∑ _a : ZMod d, R by simp [ZMod.card]]
  apply sum_le_sum
  intro a _
  let S := ((Icc 1 N).filter (fun m => m.Coprime d)).filter (fun n : ℕ => (n : ZMod d) = a)
  by_cases he : (w:ZMod d)*a = u
  · apply le_trans (b := ‖f w * ∑ m ∈ S, f m‖)
    · apply le_of_eq
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro m hm'
      rw [Nat.cast_mul,(mem_filter.mp hm').2,ite_eq_left he,hm w m
        (split_coprime hw (mem_filter.mp (mem_filter.mp hm').1).2)]
    rw [norm_mul]
    exact (mul_le_mul (hf w) (unit_sum N a f R hR hb) (norm_nonneg _) zero_le_one).trans_eq (one_mul R)
  rw [sum_eq_zero, norm_zero]
  · exact hR
  intro m hm'
  rw [Nat.cast_mul,(mem_filter.mp hm').2,ite_eq_right he]

theorem ap_initial {d X : ℕ} (hd : 0 < d) (u A : ℕ) (hA : A ≤ X)
    (f : ℕ → ℂ) (Y : ℝ) (hY : 0 < Y)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ m n, Nat.Coprime m n → f (m*n) = f m * f n)
    (hb : ∀ N ≤ X, ∀ χ : DirichletCharacter ℂ d,
      ‖∑ n ∈ Icc 1 N, f n * χ n‖ ≤ Real.sqrt (X*N:ℝ) / Y^4) :
    ‖∑ n ∈ Icc 1 A, (if (n:ZMod d) = u then f n else 0)‖ ≤
      d^3 * (X:ℝ) / Y^4 := by
  -- Split off the part made up of primes dividing the modulus.
  let : NeZero d := ⟨hd.ne'⟩
  rw [split_sum hd]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ w ∈ pieces d A, (d * (X:ℝ) / Y^4) * (Real.sqrt w)⁻¹ := by
      apply sum_le_sum
      intro w hw
      have hw1 := (mem_Icc.mp (mem_filter.mp hw).1).1
      have hwr : (1:ℝ) ≤ w := by exact_mod_cast hw1
      apply (piece_sum (A/w) w u f _ hf hm (mem_filter.mp hw).2
        (by positivity) (hb _ ((Nat.div_le_self A w).trans hA))).trans
      have hmul : ((A/w:ℕ):ℝ)*w ≤ X := by exact_mod_cast (Nat.div_mul_le_self A w).trans hA
      have hs : Real.sqrt ((X:ℝ)*↑(A/w)) * Real.sqrt w ≤ X := by
        rw [← Real.sqrt_mul (by positivity),mul_assoc]
        exact (Real.sqrt_le_iff.mpr ⟨by positivity,by rw [sq]; gcongr⟩)
      have hpos : 0 < Real.sqrt w := by positivity
      rw [← div_eq_mul_inv,le_div_iff₀ hpos]
      calc
        _ = (d:ℝ) * (Real.sqrt ((X:ℝ)*↑(A/w)) * Real.sqrt w) / Y^4 := by ring
        _ ≤ _ := by gcongr
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (piece_mass hd A) (by positivity : 0 ≤ d * (X:ℝ) / Y^4)).trans
      exact le_of_eq (by ring)

theorem ap_diff (u d k : ℕ) (hu : 1 ≤ u) (hd : 0 < d) (hk : 0 < k) (f : ℕ → ℂ) :
    (∑ i ∈ range k, f (u+i*d)) =
    (∑ n ∈ Icc 1 (u+(k-1)*d), if (n:ZMod d) = u then f n else 0) -
    ∑ n ∈ Icc 1 (u-1), if (n:ZMod d) = u then f n else 0 := by
  let g := fun n : ℕ => if (n:ZMod d) = u then f n else 0
  have he : Icc 1 (u+(k-1)*d) = Icc 1 (u-1) ∪ Icc u (u+(k-1)*d) := by
    ext n
    simp only [mem_Icc,mem_union]
    omega
  have hdis : Disjoint (Icc 1 (u-1)) (Icc u (u+(k-1)*d)) := by
    simp only [disjoint_left,mem_Icc]; omega
  rw [he,sum_union hdis,add_sub_cancel_left,← sum_filter]
  refine sum_bij (fun i _ => u+i*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.add_le_add_left
      (Nat.mul_le_mul_right d (by have := mem_range.mp hi; omega)) _⟩,?_⟩
    simp
  · intro i hi j hj hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  · intro n hn
    obtain ⟨hn,heq⟩ := mem_filter.mp hn
    obtain ⟨hun,hnk⟩ := mem_Icc.mp hn
    have hdiv : d ∣ n-u := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hun, heq, sub_self]
    obtain ⟨i,hi⟩ := hdiv
    rw [mul_comm] at hi
    refine ⟨i,mem_range.mpr ?_,by omega⟩
    have hil : i ≤ k-1 := Nat.le_of_mul_le_mul_right (by omega : i*d ≤ (k-1)*d) hd
    omega

end ATwist

namespace ATwist
open Filter Finset OAI.TwoPointCorrelations HalaszHighFrequency

theorem low_numeric {Y z K t : ℝ} (hy : 100 ≤ Y) (hz : Y ≤ z) (hk : 0 ≤ K)
    (hkz : K ≤ z) (ht : (Y/3)^10 ≤ |t|) (htz : |t| ≤ z^60) :
    2/(1+|t|) + 18*(1+|t|)*(K/z^120*z^40) ≤ 1/Y^4 := by
  have y1 : 1 ≤ Y := by linarith
  have z1 := y1.trans hz
  have y0 : 0 < Y := by linarith
  have z0 : 0 < z := by linarith
  have h1 : 2/(1+|t|) ≤ 1/(2*Y^4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (4:ℝ)*3^10 ≤ Y^3 := by
      exact (by norm_num : (4:ℝ)*3^10 ≤ 100^3).trans (by gcongr)
    linarith [mul_le_mul_of_nonneg_right h (pow_nonneg y0.le 4),
      pow_le_pow_right₀ y1 (show 7 ≤ 10 by decide)]
  have h2 : 18*(1+|t|)*(K/z^120*z^40) ≤ 1/(2*Y^4) := by
    calc
      _ ≤ 18*(2*z^60)*(z/z^120*z^40) := by
        have h : 1+|t| ≤ 2*z^60 := by linarith [one_le_pow₀ (n := 60) z1]
        gcongr
      _ = 36 / z^19 := by field_simp; norm_num
      _ ≤ 1/(2*z^4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h := mul_le_mul_of_nonneg_right (show 72 ≤ z by linarith) (pow_nonneg z0.le 4)
        linarith [pow_le_pow_right₀ z1 (show 5 ≤ 19 by decide)]
      _ ≤ _ := by gcongr
  exact (add_le_add h1 h2).trans_eq (by ring)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem high_numeric {Y z K t D N L : ℝ} (hy : 100 ≤ Y) (hz : Y ≤ z) (hk : 0 ≤ K)
    (hkz : K ≤ z) (ht : z^60 ≤ |t|) (htl : |t| ≤ L^8) (hl : L = z^120)
    (hd : 0 < D) (hn : D ≤ N) (hld : L / 2 ≤ Real.log D)
    (hnd : N / D ≤ 2 * L^20) (hdn : D / N ≤ 1 / L^20) :
    let H := K * z^40 / Real.log D
    2 * z^40 / (1 + |t|) + 9 * (1 + |t|) * H * D / N +
      H * (1 + Real.log (N / D)) ≤ 1 / Y^4 := by
  let H := K * z^40 / Real.log D
  have z1 : 1 ≤ z := by linarith
  have z0 : 0 < z := by linarith
  have hl1 : 1 ≤ L := hl ▸ one_le_pow₀ z1
  have hl0 : 0 < L := by linarith
  have hn0 : 0 < N := by linarith
  have hd0 : 0 < Real.log D := by linarith
  have hH : 0 ≤ H := by unfold H; positivity
  have hh : H ≤ 2/z^79 := by
    calc
      _ ≤ z * z^40 / (L/2) := by unfold H; gcongr
      _ = _ := by rw [hl]; field_simp
  have hh1 : H ≤ 1 := by
    apply hh.trans
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (show 2 ≤ z by linarith).trans (le_self_pow₀ z1 (by decide))
  have h1 : 2*z^40/(1+|t|) ≤ 2 / z^5 := by
    calc
      _ ≤ 2*z^40/z^60 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2/z^20 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ z1 (by decide))
  have h2 : 9*(1+|t|)*H*D/N ≤ 18/z^5 := by
    have h : 1+|t| ≤ 2*L^8 := by linarith [one_le_pow₀ (n := 8) hl1]
    calc
      _ = 9*(1+|t|)*H*(D/N) := by ring
      _ ≤ 9*(2*L^8)*1*(1/L^20) := by gcongr
      _ = 18/L^12 := by field_simp; norm_num
      _ ≤ _ := by
        have : z^5 ≤ L^12 := by rw [hl,← pow_mul]; exact pow_le_pow_right₀ z1 (by decide)
        gcongr
  have h3 : H * (1 + Real.log (N/D)) ≤ 2/z^5 := by
    have he := Real.log_le_log (by positivity) hnd
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,hl,Real.log_pow] at he
    norm_num at he
    have hsmall : 1 + Real.log (N/D) ≤ 2500*z := by
      linarith [Real.log_le_sub_one_of_pos z0,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ H * (2500*z) := mul_le_mul_of_nonneg_left hsmall hH
      _ ≤ 2/z^79 * (2500*z) := by gcongr
      _ = 2 * 2500 / z^78 := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have ha : 2500 ≤ z^2 := by nlinarith
        have := mul_le_mul_of_nonneg_right ha (pow_nonneg z0.le 5)
        linarith [pow_le_pow_right₀ z1 (show 7 ≤ 78 by decide)]
  have hb : 22/z^5 ≤ 1/Y^4 := by
    calc
      _ ≤ 1/z^4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_right (show 22 ≤ z by linarith) (pow_nonneg z0.le 4)]
      _ ≤ _ := by gcongr
  change 2 * z^40 / (1 + |t|) + 9 * (1 + |t|) * H * D / N +
      H * (1 + Real.log (N / D)) ≤ 1 / Y^4
  exact (add_le_add (add_le_add h1 h2) h3).trans ((le_of_eq (by ring)).trans hb)

theorem far_numeric {Y z C : ℝ} (hy : 100 ≤ Y) (hz : Y ≤ z)
    (hc : 0 < C) (hcy : 100*C ≤ Y) :
    C*((6*Real.log Y+1)*Real.exp (-(6*Real.log Y)) +
      Real.log (z^120)/z^120) ≤ 1/Y^4 := by
  have y0 : 0 < Y := by linarith
  have z0 : 0 < z := by linarith
  have z1 : 1 ≤ z := by linarith
  have he : Real.exp (-(6*Real.log Y)) = (Y^6)⁻¹ := by
    rw [Real.exp_neg,← Real.exp_log (show 0 < Y^6 by positivity), Real.log_pow]
    norm_num
  rw [he,mul_add]
  have h1 : C*((6*Real.log Y+1)*(Y^6)⁻¹) ≤ 1/(2*Y^4) := by
    calc
      _ ≤ C*((6*Y)*(Y^6)⁻¹) := by
        have : 6*Real.log Y + 1 ≤ 6*Y := by linarith [Real.log_le_sub_one_of_pos y0]
        gcongr
      _ = 6*C/Y^5 := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_right hcy (pow_nonneg y0.le 4),
          show 0 < C*Y^4 by positivity]
  have h2 : C*(Real.log (z^120)/z^120) ≤ 1/(2*Y^4) := by
    rw [Real.log_pow]
    push_cast
    calc
      _ ≤ z*(120*z/z^120) := by
        have := Real.log_nonneg z1
        have : Real.log z ≤ z := by linarith [Real.log_le_sub_one_of_pos z0]
        have : C ≤ z := by linarith
        gcongr
      _ = 120/z^118 := by field_simp
      _ ≤ 1/(2*z^4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have ha : 240 ≤ z^2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_right ha (pow_nonneg z0.le 4),
          pow_le_pow_right₀ z1 (show 6 ≤ 118 by decide)]
      _ ≤ _ := by gcongr
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem discrepancy_estimate :
    ∀ᶠ N : ℕ in atTop, ∀ (f : ℕ → ℂ), OneBounded f → ∀ t Y z : ℝ,
      100 ≤ Y → Y ≤ z → Real.log N = z^120 →
      squaredDistance f (mrtArchimedeanTwist t) N ≤ 6 * Real.log Y →
      Real.exp (halaszPrimeDiscrepancy f t N + 8) ≤ z^40 := by
  obtain ⟨C,hC⟩ := primeReciprocalInput
  have hll := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hll.eventually_ge_atTop (max 2400 (100*C)),eventually_ge_atTop (2:ℕ)]
    with N hL hN
  intro f hf t Y z hy hz hlog hdist
  let L := Real.log (Real.log N)
  have hL1 : 2400 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 100*C ≤ L := (le_max_right _ _).trans hL
  have hm := hC N (by exact_mod_cast hN)
  rw [mrt_sievePrimesUpTo_nat] at hm
  have hm' : (∑ p ∈ primesUpTo N, (1:ℝ)/p) ≤ 101/100*L := by
    unfold L at *
    linarith [(abs_le.mp hm).2]
  have he : L = 120*Real.log z := by unfold L; rw [hlog,Real.log_pow]; norm_num
  have hd : squaredDistance f (mrtArchimedeanTwist t) N ≤ L/20 := by
    linarith [Real.log_le_log (by linarith : 0 < Y) hz]
  have hs : (halaszPrimeDiscrepancy f t N)^2 ≤
      2 * (∑ p ∈ primesUpTo N, (1:ℝ)/p) * squaredDistance f (mrtArchimedeanTwist t) N := by
    simpa [halaszPrimeDiscrepancy] using halasz_undeleted_discrepancy_sq f hf ∅ t N
  have hs' : (halaszPrimeDiscrepancy f t N)^2 ≤ 2*(101/100*L)*(L/20) :=
    hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num))
      hd (halasz_distance_nonneg f hf N t) (by linarith))
  have hZ : halaszPrimeDiscrepancy f t N ≤ 8/25*L := by nlinarith only [hs',hL1]
  have hz0 : 0 < z := by linarith
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_pow]
  push_cast
  linarith

set_option maxHeartbeats 1000000 in
theorem small_frequency {N : ℕ} (hn : 2 ≤ N) (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : Multiplicative f) (hf : OneBounded f) (Y z t : ℝ)
    (hy : 100 ≤ Y) (hz : Y ≤ z) (hl : Real.log N = z^120)
    (hk : halaszPrimePowerLogConstant + 1 ≤ z) (ht : (Y/3)^10 ≤ |t|)
    (htz : |t| ≤ z^60) (he : Real.exp (halaszPrimeDiscrepancy f t N + 8) ≤ z^40) :
    ‖∑ n ∈ Icc 1 N, f n‖ ≤ 1/Y^4 * (N:ℝ) := by
  let G := halaszTwistedFunction f t
  let K := halaszPrimePowerLogConstant + 1
  have hK : 0 ≤ K := by unfold K halaszPrimePowerLogConstant; positivity
  have hG1 := halasz_twisted_one f h1 t
  have hGm := halasz_twisted_multiplicative f hm t
  have hGb := halasz_twisted_oneBounded f hf t
  have hc := halasz_unit_correction_mean G hGb hG1 N hn
  unfold G at hc
  rw [halasz_twisted_prime_discrepancy,hl] at hc
  have he' : (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection G n‖) ≤ K*N/z^120*z^40 :=
    hc.trans (mul_le_mul_of_nonneg_left he (by change 0 ≤ K*N/z^120; positivity))
  have hh := halasz_unit_renormalization G hGm hG1 (-t) N
  rw [abs_neg] at hh
  rw [← untwist_phase_mean f t]
  apply (norm_le_norm_sub_add _ _).trans
  refine (add_le_add (d := 2/(1+|-t|)*(N:ℝ)) hh ?_).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (OAI.JointDickman.halasz_phase_factor_decay (-t) N) (OAI.JointDickman.halasz_phase_mean_norm G hGb 0 N)
      (norm_nonneg _) (by positivity)
  rw [abs_neg]
  calc
    _ ≤ 18*(1+|t|)*(K*N/z^120*z^40) + 2/(1+|t|)*N :=
      (add_le_add (mul_le_mul_of_nonneg_left he' (by positivity)) le_rfl)
    _ = (2/(1+|t|) + 18*(1+|t|)*(K/z^120*z^40)) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (low_numeric hy hz hK hk ht htz) (by positivity)

set_option maxHeartbeats 1600000 in
theorem inverse_mean :
    ∃ A : ℝ, 100 ≤ A ∧ ∃ B : ℕ, 2 ≤ B ∧ ∀ N : ℕ, B ≤ N →
      ∀ Y : ℝ, A ≤ Y → Y^125 ≤ Real.log N →
      ∀ f : ℕ → ℂ, f 1 = 1 → Multiplicative f → OneBounded f →
      1/Y^4 * (N:ℝ) < ‖∑ n ∈ Icc 1 N, f n‖ →
      ∃ t : ℝ, |t| ≤ (Y/3)^10 ∧ squaredDistance f (mrtArchimedeanTwist t) N ≤ 6*Real.log Y := by
  obtain ⟨C,X₀,hC,hmean⟩ := halasz_general_mean_value
  let K := halaszPrimePowerLogConstant + 1
  have hK : 0 ≤ K := by unfold K halaszPrimePowerLogConstant; positivity
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (((HalaszFloor.eventually_geometry.and discrepancy_estimate).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop X₀)).and (eventually_ge_atTop 2))
  refine ⟨max 100 (max (100*C) K),le_max_left _ _,max 2 B,le_max_left _ _,?_⟩
  intro N hN Y hY hpow f h1 hm hf hbig
  obtain ⟨⟨⟨⟨hD,hDN,hlogD,hnd,hdn⟩,hdis⟩,hX⟩,hn⟩ := hB N ((le_max_right _ _).trans hN)
  obtain ⟨hy,hcy,hky⟩ := (show 100 ≤ Y ∧ 100*C ≤ Y ∧ K ≤ Y by simpa only [max_le_iff] using hY)
  have y1 : 1 ≤ Y := by linarith
  have hl1 : 1 ≤ Real.log N := (one_le_pow₀ y1).trans hpow
  let z := (Real.log N) ^ (1/120:ℝ)
  have hl : Real.log N = z^120 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log N)]
    norm_num
  have hz : Y ≤ z := by
    have hp : Y^120 ≤ z^120 := ((pow_le_pow_right₀ y1 (show 120 ≤ 125 by decide)).trans hpow).trans_eq hl
    exact le_of_pow_le_pow_left₀ (by decide) (by unfold z; positivity) hp
  by_cases hfar : ∀ t ∈ Set.Icc (-(Real.log (N:ℝ)^8)) (Real.log (N:ℝ)^8),
      6*Real.log Y ≤ squaredDistance f (mrtArchimedeanTwist t) N
  · have h := hmean N hX f h1 hm hf _ (by have := Real.log_nonneg y1; positivity) hfar
    rw [hl] at h
    exfalso
    apply hbig.not_ge
    apply h.trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (far_numeric hy hz hC hcy) (by positivity)
  push Not at hfar
  obtain ⟨t,ht,hd⟩ := hfar
  refine ⟨t,?_,hd.le⟩
  by_contra! ht'
  have he := hdis f hf t Y z hy hz hl hd.le
  apply hbig.not_ge
  rcases le_total |t| (z^60) with hlow|hhigh
  · exact small_frequency hn f h1 hm hf Y z t hy hz hl (hky.trans hz) ht'.le hlow he
  have hD0 : (0:ℝ) < HalaszFloor.D N := by exact_mod_cast (show 0 < HalaszFloor.D N by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact (div_le_iff₀ hN0).mp ((near_phase_hyperbola f h1 hm hf hD hDN t (z^40)
    (by positivity) he).trans (high_numeric hy hz hK (hky.trans hz) hhigh (abs_le.mpr ht)
      hl hD0 (by exact_mod_cast hDN) hlogD hnd hdn))

end ATwist

namespace ATwist
open Finset OAI.TwoPointCorrelations

theorem initial_large {X u d k : ℕ} {Y : ℝ} (hx : 0 < (X:ℝ)) (hy : 100 ≤ Y)
    (hyx : 2*Y ≤ X) (hu : 1 ≤ u) (hd : 0 < d) (hk : 0 < k)
    (hend : u+(k-1)*d ≤ X) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hm : ∀ m n, Nat.Coprime m n → f (m*n) = f m * f n)
    (hbig : (X:ℝ)/Y ≤ ‖∑ i ∈ range k, f (u+i*d)‖) :
    (d:ℝ) ≤ 2*Y ∧ ∃ N ≤ X, ∃ χ : DirichletCharacter ℂ d,
      Real.sqrt (X*N:ℝ) / (3*Y)^4 < ‖∑ n ∈ Icc 1 N, f n * χ n‖ := by
  have hy0 : 0 < Y := by linarith
  have hk' : (X:ℝ)/Y ≤ k :=
    hbig.trans ((norm_sum_le _ _).trans
      ((sum_le_sum (fun i _ => hf (u+i*d))).trans_eq (by simp)))
  have hk'' := (div_le_iff₀ hy0).mp hk'
  have hd' : (d:ℝ) ≤ 2*Y := by
    have he : ((k:ℝ)-1)*d ≤ X := by
      have he : (((k-1)*d:ℕ):ℝ) ≤ X := by exact_mod_cast (show (k-1)*d ≤ X by omega)
      rwa [Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one] at he
    have hk2 : 2 ≤ (k:ℝ) := le_of_mul_le_mul_right (hyx.trans hk'') hy0
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) - 1 by linarith)
    nlinarith
  refine ⟨hd',?_⟩
  by_contra! hb
  rw [ap_diff u d k hu hd hk f] at hbig
  have h := hbig.trans ((norm_sub_le _ _).trans
    (add_le_add (ap_initial hd u _ hend f (3*Y) (by positivity) hf hm hb)
      (ap_initial hd u (u-1) (by omega) f (3*Y) (by positivity) hf hm hb)))
  have h' : (X:ℝ)/Y ≤ (2*(d:ℝ)^3*X)/(3*Y)^4 := h.trans_eq (by ring)
  have hh := (div_le_div_iff₀ hy0 (by positivity)).mp h'
  have hlt : 2*(d:ℝ)^3 < 81*Y^3 := by
    have h : 2*(d:ℝ)^3 ≤ 2*(2*Y)^3 := by gcongr
    linarith [show 0 < Y^3 by positivity]
  linarith [mul_lt_mul_of_pos_right hlt (show 0 < (X:ℝ)*Y by positivity)]

theorem cutoff_numeric {X N Y : ℝ} (hx : 1 ≤ X) (hn : 0 ≤ N) (hy : 100 ≤ Y)
    (hyx : (4*Y)^125 ≤ Real.log X)
    (hbig : Real.sqrt (X*N) / (3*Y)^4 < N) :
    X ≤ N^2 ∧ (3*Y)^125 ≤ Real.log N := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Y := by linarith
  have hn0 : 0 < N := lt_of_le_of_lt (by positivity) hbig
  have ht := (div_lt_iff₀ (by positivity)).mp hbig
  have hs := pow_lt_pow_left₀ ht (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at hs
  have hx' : X < N * (3*Y)^8 := by
    apply lt_of_mul_lt_mul_right _ hn
    linarith
  have hY16 : (3*Y)^16 ≤ X := by
    calc
      _ ≤ (4*Y)^16 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (4*Y)^125 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := hyx.trans (by linarith [Real.log_le_sub_one_of_pos hx0])
  have hny : (3*Y)^8 ≤ N := by
    apply le_of_mul_le_mul_right _ (show 0 < (3*Y)^8 by positivity)
    linarith
  have hxN : X ≤ N^2 := by nlinarith
  have hl := Real.log_le_log hx0 hxN
  rw [Real.log_pow] at hl
  push_cast at hl
  have h4 : 2 * (3*Y)^125 ≤ (4*Y)^125 := by
    rw [mul_pow,mul_pow]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨hxN, by linarith⟩

end ATwist

open ATwist OAI.TwoPointCorrelations Finset

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.Anon02Twist : (by
  classical
  exact
    ∃ A C : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ (X u d k : ℕ) (Y : ℝ) (f : ℕ → ℂ),
    N ≤ X → A ≤ Y → Y ≤ Real.log X ^ (1/125 : ℝ) / 4 →
    1 ≤ u → 0 < d → 0 < k → u+(k-1)*d ≤ X → (∀ n, ‖f n‖ ≤ 1) → f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m*n) = f m * f n) → 
    (X : ℝ)/Y ≤ ‖∑ i ∈ Finset.range k, f (u+i*d)‖ →
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 2*Y ∧ ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Y^10 ∧
    (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)) ≤ 6*Real.log Y+C) := by
  obtain ⟨A,hA,B,hB,hmean⟩ := inverse_mean
  obtain ⟨C,_,hcut⟩ := halasz_distance_cutoff_loss
  refine ⟨A,6*Real.log 3+C,by linarith,B^2,?_⟩
  intro X u d k Y f hX hAY hyX hu hd hk hend hf hf1 hm hbig
  have hy : 100 ≤ Y := hA.trans hAY
  have hy0 : 0 < Y := by linarith
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by nlinarith)
  have hx0 : (0:ℝ) < X := by linarith
  have hpow : (4*Y)^125 ≤ Real.log X := by
    have ha : 4*Y ≤ Real.log X ^ (1/125:ℝ) := by linarith
    have hb := pow_le_pow_left₀ (by positivity) ha 125
    rw [← Real.rpow_mul_natCast (Real.log_nonneg hx1)] at hb
    norm_num at hb
    exact hb
  have hyx : 2*Y ≤ X := by
    have hh : 4*Y ≤ (4*Y)^125 := le_self_pow₀ (by linarith) (by decide)
    linarith [Real.log_le_sub_one_of_pos hx0]
  obtain ⟨hd',N,hnX,χ,hχ⟩ := initial_large hx0 hy hyx hu hd hk hend f hf hm hbig
  let g : ℕ → ℂ := fun n => f n * χ n
  have hg : OneBounded g := by
    intro n _
    unfold g
    rw [norm_mul]
    exact (mul_le_mul (hf n) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hg1 : g 1 = 1 := by simp [g,hf1]
  have hgm : OAI.TwoPointCorrelations.Multiplicative g := by
    intro m n _ _ hc
    simp only [g,hm m n hc,Nat.cast_mul,map_mul]
    ring
  have htriv : ‖∑ n ∈ Icc 1 N, g n‖ ≤ N := by
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum (fun n hn => hg n (mem_Icc.mp hn).1)).trans_eq (by simp)
  obtain ⟨hxN,hYN⟩ := cutoff_numeric hx1 (Nat.cast_nonneg N) hy hpow (hχ.trans_le htriv)
  have hxN' : X ≤ N^2 := by exact_mod_cast hxN
  have hBN : B ≤ N := by nlinarith
  have hlarge : 1/(3*Y)^4 * (N:ℝ) < ‖∑ n ∈ Icc 1 N, g n‖ := by
    apply lt_of_le_of_lt _ hχ
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnX) (by positivity))) (by positivity)
  obtain ⟨t,ht,hdist⟩ := hmean N hBN (3*Y) (by linarith) hYN g hg1 hgm hg hlarge
  rw [show 3*Y/3 = Y by ring] at ht
  refine ⟨d,hd,hd',χ⁻¹,t,ht,?_⟩
  have hh := hcut g hg N X (hB.trans hBN) hnX
    (hxN'.trans (Nat.pow_le_pow_right (by omega) (by decide))) t
  rw [Real.log_mul (by norm_num) hy0.ne'] at hdist
  have he : squaredDistance g (mrtArchimedeanTwist t) X ≤
      6 * Real.log Y + (6 * Real.log 3 + C) := by linarith
  apply le_trans _ he
  rw [squaredDistance,HalaszCompact.primesUpTo_eq]
  apply le_of_eq
  apply sum_congr _ _
  · ext p
    simp only [mem_filter]
  intro p _
  rw [MulChar.star_apply',inv_inv]
  unfold g mrtArchimedeanTwist
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf
