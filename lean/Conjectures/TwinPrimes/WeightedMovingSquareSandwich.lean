import Mathlib

namespace SqExp

open ArithmeticFunction

noncomputable def mu (n : ℕ) : ℝ := ArithmeticFunction.moebius n

noncomputable def s (u n : ℕ) : ℝ := ∑ r ∈ Finset.Icc 1 u, if r^2 ∣ n then mu r else 0

theorem unit (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem signed {n : ℕ} (_hn : 0 < n) : mu n = (-1:ℝ)^n.primeFactorsList.length * (mu n)^2 := by
  unfold mu
  by_cases h : Squarefree n
  · have hs : (moebius n : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree h
    rw [hs, mul_one, moebius_apply_of_squarefree h, cardFactors_apply]
    push_cast
    rfl
  · simp [moebius_eq_zero_of_not_squarefree h]

theorem root_sqfree {n : ℕ} : Nat.floorRoot 2 n = 1 ↔ Squarefree n := by
  constructor
  · intro h r hr
    rw [← sq, Nat.pow_dvd_iff_dvd_floorRoot, h] at hr
    exact isUnit_of_dvd_one hr
  · intro h
    refine Nat.isUnit_iff.mp (h _ ?_)
    rw [← sq]
    exact Nat.floorRoot_pow_dvd

theorem full {n u : ℕ} (hn : 0 < n) (hu : Nat.sqrt n ≤ u) : s u n = (mu n)^2 := by
  have hr : Nat.floorRoot 2 n ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn.ne'⟩
  have he : (Finset.Icc 1 u).filter (fun r => r^2 ∣ n) = (Nat.floorRoot 2 n).divisors := by
    ext r
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.pow_dvd_iff_dvd_floorRoot]
    refine ⟨fun h => ⟨h.2, hr⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hr), ?_⟩, h.1⟩⟩
    exact (Nat.le_sqrt'.mpr (Nat.le_of_dvd hn (Nat.pow_dvd_iff_dvd_floorRoot.mpr h.1))).trans hu
  have hz : (∑ r ∈ (Nat.floorRoot 2 n).divisors, moebius r) = moebius n ^ 2 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply, moebius_sq]
    simp only [root_sqfree]
  rw [s, ← Finset.sum_filter, he]
  unfold mu
  exact_mod_cast hz

end SqExp

namespace SqExp

theorem full_root {n u : ℕ} (hn : 0 < n) (hu : Nat.floorRoot 2 n ≤ u) :
    s u n = (mu n)^2 := by
  rw [← full hn (le_max_right u (Nat.sqrt n))]
  unfold s
  apply Finset.sum_subset
  · exact Finset.Icc_subset_Icc le_rfl (le_max_left _ _)
  intro r hr h
  apply ite_eq_right
  intro hd
  have hp : 0 < Nat.floorRoot 2 n :=
    Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide, hn.ne'⟩)
  exact h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
    (Nat.le_of_dvd hp (Nat.pow_dvd_iff_dvd_floorRoot.mp hd)).trans hu⟩)

theorem lower (J d e : ℕ) (hJ : 0 < J) (hd : 0 < d) (he : 0 < e) (w : ℝ) (hw : 0 ≤ w) :
    (∑ k ∈ Finset.Ioc J (2*J), if k^2 ∣ d ∧ Nat.Coprime k (d/k^2) ∧ Squarefree k ∧
      Squarefree (d/k^2) ∧ Squarefree e then w else 0) ≤
    w * |(mu d)^2*(mu e)^2-s J d*s J e| := by
  let H := fun k : ℕ => k^2 ∣ d ∧ Nat.Coprime k (d/k^2) ∧ Squarefree k ∧
      Squarefree (d/k^2) ∧ Squarefree e
  by_cases h : ∃ k ∈ Finset.Ioc J (2*J), H k
  · obtain ⟨k, hk, hkH⟩ := h
    have ⟨hkd, _, hkf, hq, hef⟩ := hkH
    obtain ⟨hkJ, hk₂⟩ := Finset.mem_Ioc.mp hk
    have hk0 := hJ.trans hkJ
    have hroot : Nat.floorRoot 2 d = k := by
      obtain ⟨r, hr⟩ := Nat.pow_dvd_iff_dvd_floorRoot.mp hkd
      have hv : (k^2) * (r^2) ∣ (k^2) * (d / k^2) := by
        rw [Nat.mul_div_cancel' hkd, ← mul_pow, ← hr]
        exact Nat.floorRoot_pow_dvd
      have hvr := Nat.dvd_of_mul_dvd_mul_left (pow_pos hk0 2) hv
      rw [Nat.pow_dvd_iff_dvd_floorRoot, root_sqfree.mpr hq] at hvr
      rw [hr, Nat.eq_one_of_dvd_one hvr, mul_one]
    have unique : ∀ r ∈ Finset.Ioc J (2*J), r ≠ k → ¬r^2 ∣ d := by
      intro r hr hne hrd
      rw [Nat.pow_dvd_iff_dvd_floorRoot, hroot] at hrd
      exact hne (Nat.eq_of_dvd_of_lt_two_mul hk0.ne' hrd
        (hk₂.trans_lt (Nat.mul_lt_mul_of_pos_left (Finset.mem_Ioc.mp hr).1 (by decide)))).symm
    rw [Finset.sum_eq_single_of_mem k hk (fun r hr hn => ite_eq_right (fun h => unique r hr hn h.1))]
    rw [ite_eq_left hkH]
    have se : s J e = (mu e)^2 := full_root he (by rw [root_sqfree.mpr hef]; exact hJ)
    have me : (mu e)^2 = 1 := by
      unfold mu
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hef
    have mk : |mu k| = 1 := by
      unfold mu
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hkf
    have add : (mu d)^2 = s J d + mu k := by
      rw [← full_root hd (show Nat.floorRoot 2 d ≤ 2*J by rwa [hroot])]
      have hset : Finset.Icc 1 (2*J) = Finset.Icc 1 J ∪ Finset.Ioc J (2*J) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdis : Disjoint (Finset.Icc 1 J) (Finset.Ioc J (2*J)) := by
        rw [Finset.disjoint_left]
        exact fun r hr hs => (Finset.mem_Ioc.mp hs).1.not_ge (Finset.mem_Icc.mp hr).2
      unfold s
      rw [hset, Finset.sum_union hdis, Finset.sum_eq_single_of_mem k hk
        (fun r hr hn => ite_eq_right (unique r hr hn)), ite_eq_left hkd]
    rw [se, me, add, mul_one, mul_one, add_sub_cancel_left, mk, mul_one]
  · have hz : ∀ k ∈ Finset.Ioc J (2*J), ¬H k := fun k hk h' => h ⟨k, hk, h'⟩
    rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (hz k hk))]
    exact mul_nonneg hw (abs_nonneg _)

end SqExp

namespace SqExp

theorem good {d e J P : ℕ} (hd : 0 < d) (he : 0 < e) (hj : J ≤ P)
    (hd' : ∀ r : ℕ, r^2 ∣ d → r ≤ P) (he' : ∀ r : ℕ, r^2 ∣ e → r ≤ P)
    (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1) :
    w * |(mu d)^2*(mu e)^2-s J d*s J e| ≤ ∑ k ∈ Finset.Icc 1 P, ∑ l ∈ Finset.Icc 1 P,
      if (J < k ∨ J < l) ∧ k^2 ∣ d ∧ l^2 ∣ e then (1:ℝ) else 0 := by
  have hs (n : ℕ) : s J n = ∑ k ∈ Finset.Icc 1 P, if k ≤ J then
      (if k^2 ∣ n then mu k else 0) else 0 := by
    have hsub : (Finset.Icc 1 P).filter (fun k => k ≤ J) = Finset.Icc 1 J := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hsub, s]
  refine (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans ?_
  rw [← full_root hd (hd' _ Nat.floorRoot_pow_dvd), ← full_root he (he' _ Nat.floorRoot_pow_dvd),
      hs d, hs e, s, s]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  by_cases hkd : k^2 ∣ d
  · by_cases hle : l^2 ∣ e
    · have hk : |mu k| * |mu l| ≤ 1 := by
        exact (mul_le_of_le_one_left (abs_nonneg _) (unit k)).trans (unit l)
      by_cases hkJ : k ≤ J <;> by_cases hlJ : l ≤ J <;>
        simp [hkd, hle, hkJ, hlJ, not_le.symm, hk]
    · simp [hle]
  · simp [hkd]

end SqExp


namespace SqExp

private theorem bad_terms {m d : ℕ} (J : ℕ) (hm : 0 < m) (hd : d ∣ m) :
    |s J d| ≤ (m.divisors.card : ℝ) ∧ |(mu d)^2| ≤ (m.divisors.card : ℝ) := by
  constructor
  · rw [s, ← Finset.sum_filter]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun k _ => unit k)).trans ?_
    rw [nsmul_eq_mul,mul_one]
    norm_cast
    apply Finset.card_le_card
    intro k hk
    exact Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_pow_dvd (by decide) (Finset.mem_filter.mp hk).2).trans hd, hm.ne'⟩
  · rw [abs_pow]
    refine (pow_le_one₀ (abs_nonneg _) (unit d)).trans ?_
    exact_mod_cast Finset.one_le_card.mpr ⟨1,Nat.one_mem_divisors.mpr hm.ne'⟩

private theorem bad_count {a b c : ℕ} (h : c ≤ a*b) :
    c • ((a:ℝ)*b + (a:ℝ)*b) ≤ 2*(a:ℝ)^2*(b:ℝ)^2 := by
  rw [nsmul_eq_mul]
  have hc : (c:ℝ) ≤ (a:ℝ)*b := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ (a:ℝ)*b + (a:ℝ)*b by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem bad (X J : ℕ) (A : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (wt : (ℕ × ℕ) × (ℕ × ℕ) → ℝ) (M : Finset ℕ)
    (ha : ∀ z ∈ A, X < z.1.1*z.2.1 ∧ z.1.2*z.2.2 = z.1.1*z.2.1+2)
    (hw : ∀ z ∈ A, 0 ≤ wt z ∧ wt z ≤ 1) (hm : ∀ m ∈ M, 0 < m) :
    (∑ z ∈ A with z.1.1*z.2.1 ∈ M,
      wt z * |(mu z.2.1)^2*(mu z.2.2)^2 - s J z.2.1*s J z.2.2|) ≤
    ∑ m ∈ M, 2*(m.divisors.card : ℝ)^2*((m+2).divisors.card : ℝ)^2 := by
  let D := (ℕ × ℕ) × (ℕ × ℕ)
  let p := fun z : D => z.1.1*z.2.1
  let F := A.filter (fun z => p z ∈ M)
  have hmap : ∀ z ∈ F, p z ∈ M := fun _ hz => (Finset.mem_filter.mp hz).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun m hmM => ?_
  have hpos := hm m hmM
  have hpos' : 0 < m+2 := by omega
  let W := F.filter (fun z => p z = m)
  have hline (z : D) (hz : z ∈ W) :
      z ∈ A ∧ z.1.1*z.2.1 = m ∧ z.1.2*z.2.2 = m+2 := by
    obtain ⟨hz',hzp⟩ := Finset.mem_filter.mp hz
    have hA := (Finset.mem_filter.mp hz').1
    exact ⟨hA,hzp,(ha z hA).2.trans (congrArg (·+2) hzp)⟩
  have hdvd (z : D) (hz : z ∈ W) : z.2.1 ∣ m ∧ z.2.2 ∣ m+2 := by
    obtain ⟨_,h₁,h₂⟩ := hline z hz
    exact ⟨⟨z.1.1,h₁.symm.trans (mul_comm _ _)⟩,⟨z.1.2,h₂.symm.trans (mul_comm _ _)⟩⟩
  have hcard : W.card ≤ m.divisors.card * (m+2).divisors.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun z : D => z.2)
    · intro z hz
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(hdvd z hz).1,hpos.ne'⟩,
        Nat.mem_divisors.mpr ⟨(hdvd z hz).2,hpos'.ne'⟩⟩
    · intro z hz y hy hzy
      obtain ⟨_,za,zb⟩ := hline z hz
      obtain ⟨_,ya,yb⟩ := hline y hy
      change z.2 = y.2 at hzy
      rw [hzy] at za zb
      exact Prod.ext (Prod.ext
        (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos (hdvd y hy).1 hpos) (za.trans ya.symm))
        (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos (hdvd y hy).2 hpos') (zb.trans yb.symm))) hzy
  let T := (m.divisors.card : ℝ) * ((m+2).divisors.card : ℝ)
  refine (Finset.sum_le_card_nsmul W _ (T+T) ?_).trans ?_
  · intro z hz
    obtain ⟨hs,hmu⟩ := bad_terms J hpos (hdvd z hz).1
    obtain ⟨hs',hmu'⟩ := bad_terms J hpos' (hdvd z hz).2
    refine (mul_le_of_le_one_left (abs_nonneg _) (hw z (hline z hz).1).2).trans ?_
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hmu hmu' (abs_nonneg _) (by positivity))
      (mul_le_mul hs hs' (abs_nonneg _) (by positivity))
  · exact bad_count hcard

end SqExp


namespace SqCount

theorem count {u N m : ℕ} (hm : 0 < m) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i, P i → ∀ j, P j → Nat.ModEq m j i) :
    (((Finset.Ico u (u+N)).filter P).card : ℝ) ≤ (N : ℝ)/m + 1 := by
  have hcard : ((Finset.Ico u (u+N)).filter P).card ≤ (Finset.range (N / m + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (i-u)/m)
    · intro i hi
      have hi' := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i-u ≤ N)))
    · intro i hi j hj he
      have hi' := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      have hh : (i-u) % m = (j-u) % m :=
        (h j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2).sub_right hi'.1 hj'.1
      have hk := Nat.div_add_mod (i-u) m
      change (i-u)/m = (j-u)/m at he
      rw [he, hh, Nat.div_add_mod] at hk
      omega
  rw [Finset.card_range] at hcard
  refine le_trans (b := ((N/m:ℕ):ℝ) + 1) (by exact_mod_cast hcard) ?_
  exact add_le_add_left ((le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
    (by exact_mod_cast Nat.div_mul_le_self N m)) _

theorem tail {R L : ℕ} (hr : 0 < R) :
    (∑ k ∈ Finset.Ioc R L, (1:ℝ) / (k:ℝ)^2) ≤ 1 / (R:ℝ) := by
  by_cases h : R ≤ L
  · suffices (∑ k ∈ Finset.Ioc R L, (1:ℝ) / (k:ℝ)^2) + 1 / (L:ℝ) ≤ 1 / (R:ℝ) by
      exact le_trans (le_add_of_nonneg_right (by positivity)) this
    induction L, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Ioc_succ_top hj, add_assoc]
      push_cast
      have hpos : (0:ℝ) < j := by exact_mod_cast lt_of_lt_of_le hr hj
      apply le_trans _ ih
      apply add_le_add_right
      field_simp
      linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

end SqCount


namespace SqCount

theorem modulus {a b k l m n : ℕ} (_ha : Odd a) (_hb : Odd b) (hm : Odd m) (hn : Odd n)
    (h1 : a*k^2 ∣ m) (h2 : b*l^2 ∣ m+2) (h3 : a*k^2 ∣ n) (h4 : b*l^2 ∣ n+2) :
    Nat.ModEq (2*a*b*k^2*l^2) n m := by
  have cp : Nat.Coprime (a*k^2) (b*l^2) :=
    Nat.Coprime.of_dvd_left h1 (Nat.Coprime.of_dvd_right h2
      (Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr hm)))
  have c2 : Nat.Coprime 2 (a*k^2 * (b*l^2)) :=
    (Nat.Coprime.of_dvd_right h1 (Nat.coprime_two_left.mpr hm)).mul_right
      (Nat.Coprime.of_dvd_right h2 (Nat.coprime_two_left.mpr (by
        rw [Nat.odd_iff]; have := Nat.odd_iff.mp hm; omega)))
  rw [show 2*a*b*k^2*l^2 = 2 * (a*k^2 * (b*l^2)) by ring,
    ← Nat.modEq_and_modEq_iff_modEq_mul c2, ← Nat.modEq_and_modEq_iff_modEq_mul cp]
  refine ⟨(Nat.odd_iff.mp hn).trans (Nat.odd_iff.mp hm).symm, ?_, ?_⟩
  · exact (Nat.modEq_zero_iff_dvd.mpr h3).trans (Nat.modEq_zero_iff_dvd.mpr h1).symm
  · exact Nat.ModEq.add_right_cancel' 2
      ((Nat.modEq_zero_iff_dvd.mpr h4).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm)

theorem total (X R J P : ℕ) (_hr : 0 < R) (hj : 0 < J) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 R) :
    (∑ a ∈ B, ∑ b ∈ B, ∑ k ∈ Finset.Icc 1 P, ∑ l ∈ Finset.Icc 1 P,
      if J < k ∨ J < l then ((X:ℝ)/(2*a*b*(k:ℝ)^2*(l:ℝ)^2) + 1) else 0)
      ≤ 2*X*(1+Real.log R)^2/J + (R:ℝ)^2*(P:ℝ)^2 := by
  let A := Finset.Icc 1 P
  let d := fun i : ℕ => 1/(i:ℝ)
  let f := fun i : ℕ => 1/(i:ℝ)^2
  let g := fun i : ℕ => if J < i then f i else 0
  have hf : (∑ k ∈ A, f k) ≤ 2 := by
    have hs : A ⊆ insert 1 (Finset.Ioc 1 P) := by
      intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (by
      intros; unfold f; positivity)) ?_
    rw [Finset.sum_insert (by simp)]
    have ht : (∑ k ∈ Finset.Ioc 1 P, f k) ≤ 1 := by
      simpa [f] using tail (R := 1) (L := P) (by decide)
    have : f 1 = 1 := by norm_num [f]
    linarith
  have hg : (∑ i ∈ A, g i) ≤ 1/(J:ℝ) := by
    have he : A.filter (fun i => J < i) = Finset.Ioc J P := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    unfold g
    rw [← Finset.sum_filter, he]
    exact tail hj
  have hd : (∑ i ∈ B, d i) ≤ 1 + Real.log R := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hB (by
      intros; unfold d; positivity)) ?_
    simpa [harmonic_eq_sum_Icc, d] using harmonic_le_one_add_log R
  have hf0 : 0 ≤ ∑ i ∈ A, f i := by unfold f; positivity
  have hg0 : 0 ≤ ∑ i ∈ A, g i := by
    apply Finset.sum_nonneg
    intro i _
    unfold g f
    split <;> positivity
  have hd0 : 0 ≤ ∑ i ∈ B, d i := by unfold d; positivity
  have he : (∑ k ∈ A, ∑ l ∈ A, (g k * f l + f k * g l)) ≤ 4/(J:ℝ) := by
    simp_rw [Finset.sum_add_distrib]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
    have ht := mul_le_mul hg hf hf0 (by positivity)
    rw [mul_comm (∑ i ∈ A, f i)]
    exact (add_le_add ht ht).trans_eq (by ring)
  have hc : (B.card : ℝ) ≤ (R:ℝ) := by
    exact_mod_cast (show B.card ≤ R by simpa [Nat.card_Icc] using Finset.card_le_card hB)
  calc
    _ ≤ ∑ a ∈ B, ∑ b ∈ B, ∑ k ∈ A, ∑ l ∈ A,
        (((X:ℝ)/2*(d a*d b))*(g k*f l + f k*g l) + 1) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
      have h0 : 0 ≤ (X:ℝ)/2*(d a*d b)*(f k*f l) := by unfold d f; positivity
      rw [show (X:ℝ)/(2*a*b*(k:ℝ)^2*(l:ℝ)^2) =
        (X:ℝ)/2*(d a*d b)*(f k*f l) by unfold d f; simp only [div_eq_mul_inv, mul_inv]; ring]
      unfold g
      split_ifs <;> first | omega | linarith
    _ = (X:ℝ)/2*(∑ a ∈ B, d a)^2 * (∑ k ∈ A, ∑ l ∈ A, (g k*f l + f k*g l))
        + (B.card:ℝ)^2 * (P:ℝ)^2 := by
      let w := fun k l => g k*f l + f k*g l
      change (∑ a ∈ B, ∑ b ∈ B, ∑ k ∈ A, ∑ l ∈ A,
        (((X:ℝ)/2*(d a*d b)) * w k l + 1)) =
        (X:ℝ)/2*(∑ a ∈ B, d a)^2 * (∑ k ∈ A, ∑ l ∈ A, w k l)
        + (B.card:ℝ)^2 * (P:ℝ)^2
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        rw [sq, Finset.sum_mul_sum B B d d]
        simp_rw [Finset.mul_sum]
      · simp [A, Finset.sum_const, Nat.card_Icc]
        ring
    _ ≤ _ := by
      have he0 : 0 ≤ ∑ k ∈ A, ∑ l ∈ A, (g k * f l + f k * g l) := by
        simp_rw [Finset.sum_add_distrib]
        rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
        positivity
      apply add_le_add
      · have hh := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd 2)
          (by positivity : 0 ≤ (X:ℝ)/2)) he he0 (by positivity)
        exact hh.trans_eq (by ring)
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) (by positivity)

end SqCount

namespace SqCount

private abbrev Z := (ℕ × ℕ) × (ℕ × ℕ)

set_option maxHeartbeats 800000 in
private theorem grid (X R J P : ℕ) (hr : 0 < R) (hj : 0 < J) (B : Finset ℕ)
    (hB : ∀ a ∈ B, a ∈ Finset.Icc 1 R ∧ Odd a) (A : Finset Z)
    (ha : ∀ z ∈ A, z.1.1 ∈ B ∧ z.1.2 ∈ B ∧ Odd z.2.1 ∧ X < z.1.1*z.2.1 ∧
      z.1.1*z.2.1 ≤ 2*X ∧ z.1.2*z.2.2=z.1.1*z.2.1+2) :
    (∑ z ∈ A, ∑ k ∈ Finset.Icc 1 P, ∑ l ∈ Finset.Icc 1 P,
      if (J < k ∨ J < l) ∧ k^2 ∣ z.2.1 ∧ l^2 ∣ z.2.2 then (1:ℝ) else 0)
    ≤ 2*X*(1+Real.log R)^2/J + (R:ℝ)^2*(P:ℝ)^2 := by
  let U := Finset.Icc 1 P
  let c := fun (z : Z) (a b k l : ℕ) =>
    if z.1.1=a ∧ z.1.2=b ∧ (J < k ∨ J < l) ∧ k^2 ∣ z.2.1 ∧ l^2 ∣ z.2.2 then (1:ℝ) else 0
  have hsum : ∀ z ∈ A, (∑ k ∈ U, ∑ l ∈ U,
      if (J < k ∨ J < l) ∧ k^2 ∣ z.2.1 ∧ l^2 ∣ z.2.2 then (1:ℝ) else 0) =
      ∑ a ∈ B, ∑ b ∈ B, ∑ k ∈ U, ∑ l ∈ U, c z a b k l := by
    intro z hz
    obtain ⟨h1,h2,_⟩ := ha z hz
    rw [Finset.sum_eq_single_of_mem z.1.1 h1, Finset.sum_eq_single_of_mem z.1.2 h2]
    · simp [c]
    · intro b _ hb
      simp [c,Ne.symm hb]
    · intro a _ h
      simp [c,Ne.symm h]
  refine le_trans (le_of_eq (Finset.sum_congr rfl hsum)) ?_
  refine le_trans ?_ (total X R J P hr hj B (fun a h => (hB a h).1))
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a ha' => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b hb' => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l hl => ?_
  by_cases h : J < k ∨ J < l
  · have pa := (Finset.mem_Icc.mp (hB a ha').1).1
    have pb := (Finset.mem_Icc.mp (hB b hb').1).1
    have pk := (Finset.mem_Icc.mp hk).1
    have pl := (Finset.mem_Icc.mp hl).1
    let W := fun m : ℕ => Odd m ∧ a*k^2 ∣ m ∧ b*l^2 ∣ m+2
    have hw := count (u := X+1) (N := X) (m := 2*a*b*k^2*l^2) (by positivity)
      W (fun _ hi _ hj' => modulus (hB a ha').2 (hB b hb').2 hi.1 hj'.1 hi.2.1 hi.2.2 hj'.2.1 hj'.2.2)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hw
    rw [ite_eq_left h]
    unfold c
    rw [Finset.sum_boole]
    refine le_trans ?_ hw
    norm_cast
    apply Finset.card_le_card_of_injOn (fun z => a*z.2.1)
    · intro z hz
      obtain ⟨hz,hza,hzb,_,hd,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨_,_,ho,hu,hv,heq⟩ := ha z hz
      rw [hza] at hu hv heq
      rw [hzb] at heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (show X+1 ≤ a*z.2.1 ∧ a*z.2.1 < X+1+X by omega),
        (hB a ha').2.mul ho, mul_dvd_mul_left _ hd, heq ▸ mul_dvd_mul_left _ he⟩
    · intro z hz y hy hxy
      obtain ⟨hz,hza,hzb,_⟩ := Finset.mem_filter.mp hz
      obtain ⟨hy,hya,hyb,_⟩ := Finset.mem_filter.mp hy
      have ez := (ha z hz).2.2.2.2.2
      have ey := (ha y hy).2.2.2.2.2
      change a*z.2.1 = a*y.2.1 at hxy
      rw [hza,hzb,hxy] at ez
      rw [hya,hyb] at ey
      exact Prod.ext (Prod.ext (hza.trans hya.symm) (hzb.trans hyb.symm))
        (Prod.ext (Nat.eq_of_mul_eq_mul_left pa hxy)
          (Nat.eq_of_mul_eq_mul_left pb (ez.trans ey.symm)))
  · simp [c,h]

end SqCount

set_option maxHeartbeats 1000000 in
theorem Conjectures.TwinPrimes.WeightedMovingSquareSandwich : (by
  classical
  exact
    let mu := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
    ∀ (X R J P : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℝ), 0 < X → 0 < R → 0 < J → J ≤ P →
    let B := (Finset.Icc 1 R).filter Odd
    let T := (Finset.Icc 1 (2*X+2)).filter Odd
    let A := ((B ×ˢ B) ×ˢ (T ×ˢ T)).filter fun z => X < z.1.1*z.2.1 ∧ z.1.1*z.2.1 ≤ 2*X ∧ z.1.2*z.2.2=z.1.1*z.2.1+2
    let wt := fun z : (ℕ × ℕ) × (ℕ × ℕ) => w z.1.1 z.1.2 z.2.1 z.2.2
    (∀ z ∈ A, 0 ≤ wt z ∧ wt z ≤ 1) →
    let s := fun n : ℕ => ∑ k ∈ Finset.Icc 1 J, if k^2 ∣ n then mu k else 0
    let E := ∑ z ∈ A, wt z * |(mu z.2.1)^2*(mu z.2.2)^2-s z.2.1*s z.2.2|
    let H := fun d e k : ℕ => k^2 ∣ d ∧ Nat.Coprime k (d/k^2) ∧ Squarefree k ∧ Squarefree (d/k^2) ∧ Squarefree e
    let M := (Finset.Ioc X (2*X)).filter fun m => ∃ r : ℕ, P < r ∧ (r^2 ∣ m ∨ r^2 ∣ m+2)
    let t := fun m : ℕ => (m.divisors.card : ℝ)
    (∑ z ∈ A, ∑ k ∈ Finset.Ioc J (2*J), if H z.2.1 z.2.2 k then wt z else 0) ≤ E ∧
    E ≤ (∑ m ∈ M, 2*(t m)^2*(t (m+2))^2) + 2*X*(1+Real.log R)^2/J + (R:ℝ)^2 * (P:ℝ)^2) := by

  classical
  intro mu X R J P w hX hR hJ hJP B T A wt hw s E H M t
  have facts (z) (hz : z ∈ A) : z.1.1 ∈ B ∧ z.1.2 ∈ B ∧ z.2.1 ∈ T ∧ z.2.2 ∈ T ∧
      X < z.1.1*z.2.1 ∧ z.1.1*z.2.1 ≤ 2*X ∧ z.1.2*z.2.2=z.1.1*z.2.1+2 := by
    obtain ⟨hz,hr⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hz
    exact ⟨(Finset.mem_product.mp h1).1,(Finset.mem_product.mp h1).2,
      (Finset.mem_product.mp h2).1,(Finset.mem_product.mp h2).2,hr⟩
  have pos (d) (hd : d ∈ T) : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  constructor
  · refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨_,_,hd,he,_⟩ := facts z hz
    exact SqExp.lower J _ _ hJ (pos _ hd) (pos _ he) _ (hw z hz).1
  rw [add_assoc]
  unfold E
  rw [← Finset.sum_filter_add_sum_filter_not A (fun z => z.1.1*z.2.1 ∈ M)]
  apply add_le_add
  · refine SqExp.bad X J A wt M ?_ hw ?_
    · intro z hz
      obtain ⟨_,_,_,_,ha,_,hb⟩ := facts z hz
      exact ⟨ha,hb⟩
    · intro m hm
      exact lt_trans hX (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
  let G := A.filter (fun z => z.1.1*z.2.1 ∉ M)
  have hg := SqCount.grid X R J P hR hJ B (fun _ h => Finset.mem_filter.mp h) G (by
    intro z hz
    obtain ⟨ha,hb,hd,_,h⟩ := facts z (Finset.mem_filter.mp hz).1
    exact ⟨ha,hb,(Finset.mem_filter.mp hd).2,h⟩)
  refine le_trans (Finset.sum_le_sum ?_) hg
  intro z hz
  obtain ⟨hz',hm⟩ := Finset.mem_filter.mp hz
  obtain ⟨_,_,hd,he,hx,hy,heq⟩ := facts z hz'
  apply SqExp.good (pos _ hd) (pos _ he) hJP _ _ _ (hw z hz')
  · intro r hr
    by_contra! h
    exact hm (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hx,hy⟩,r,h,Or.inl (dvd_mul_of_dvd_right hr _)⟩)
  · intro r hr
    by_contra! h
    refine hm (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hx,hy⟩,r,h,Or.inr ?_⟩)
    rw [← heq]
    exact dvd_mul_of_dvd_right hr _
