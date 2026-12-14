import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/LongGcd.lean, Apache-2.0. -/

/-!
# An average of the gcd factor in the off-diagonal Weil estimate

We use the row coordinates and frequency identity of logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 013 and 015 (Apache-2.0).
The interval divisor count below is adapted from Part 013.

A nonzero signed frequency lets us average first over the long coordinate.
The two factors of the remaining modulus are then handled separately,
by clearing the gcd in the signed frequency identity.  The common divisor
of the two second coordinates survives to the first power.  The two
divisors arising from the common variable f are averaged arithmetically.
-/

noncomputable section
namespace FIGold

open Finset Goldbach.Dyadic2k.HighModulus

private theorem long_card_dvd (U d : ℕ) (hd : 0 < d) :
    ((Icc 1 U).filter fun n => d ∣ n).card ≤ U / d := by
  have hc : ((Icc 1 U).filter fun n => d ∣ n).card ≤ (Icc 1 (U / d)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n / d)
    · intro n hn
      obtain ⟨hn, hdvd⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hdvd) hd, Nat.div_le_div_right hn₂⟩
    · intro n hn m hm hdiv
      exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
        ((congrArg (fun j : ℕ => j * d) hdiv).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc

private theorem long_gcd_average {X n U : ℕ} (hn : 0 < n) (hX : n ≤ X)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 U) :
    (∑ a ∈ S, (n.gcd a : ℝ)) ≤ (U : ℝ) * r3Tau X := by
  suffices h : (∑ a ∈ S, n.gcd a) ≤ U * r3Tau X by exact_mod_cast h
  calc
    (∑ a ∈ S, n.gcd a) ≤ ∑ a ∈ Icc 1 U, n.gcd a := sum_le_sum_of_subset hS
    _ ≤ ∑ a ∈ Icc 1 U, ∑ d ∈ n.divisors, if d ∣ a then d else 0 := by
      refine sum_le_sum fun a _ => ?_
      rw [← sum_filter]
      exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n a, hn.ne'⟩,
          Nat.gcd_dvd_right n a⟩)
    _ = ∑ d ∈ n.divisors, ∑ a ∈ Icc 1 U, if d ∣ a then d else 0 := sum_comm
    _ ≤ ∑ _d ∈ n.divisors, U := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right d (long_card_dvd U d (Nat.pos_of_mem_divisors hd))).trans
        (Nat.div_mul_le_self U d)
    _ ≤ U * r3Tau X := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left U (r3Tau_bound hn hX)

private theorem long_signed_average {X n : ℕ} (hn : 0 < n) (hX : n ≤ X) (B : ℕ) :
    (∑ h ∈ r3SignedFrequencies B, (n.gcd h.natAbs : ℝ)) ≤ 2 * (B : ℝ) * r3Tau X := by
  let S := Icc 1 B
  let pos := fun a : ℕ => (a : ℤ)
  let neg := fun a : ℕ => -(a : ℤ)
  have hsplit : r3SignedFrequencies B = S.image pos ∪ S.image neg := by
    ext h
    simp only [r3SignedFrequencies, mem_erase, mem_Icc, mem_union, mem_image, S, pos, neg]
    constructor
    · intro hmem
      by_cases hp : 0 < h
      · exact Or.inl ⟨h.natAbs, by omega, by omega⟩
      · exact Or.inr ⟨h.natAbs, by omega, by omega⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
  have hdisj : Disjoint (S.image pos) (S.image neg) := by
    rw [Finset.disjoint_left]
    intro h hh hh'
    simp only [mem_image, S, mem_Icc, pos, neg] at hh hh'
    obtain ⟨a, ha, eq⟩ := hh
    obtain ⟨b, hb, eq'⟩ := hh'
    omega
  have hp : Set.InjOn pos S := fun a _ b _ h => by simpa [pos] using h
  have hm : Set.InjOn neg S := fun a _ b _ h => by simpa [neg] using h
  rw [hsplit, sum_union hdisj, sum_image hp, sum_image hm]
  simp only [pos, neg, Int.natAbs_neg, Int.natAbs_natCast]
  rw [← two_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (long_gcd_average hn hX (S := S) (U := B) (by exact Subset.rfl))
    (by norm_num)

private theorem long_mul_dvd (n u v : ℕ) :
    n.gcd (u * v) ∣ n.gcd u * n.gcd v := by
  have d := Nat.gcd_dvd_left n (u * v)
  exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right n (u * v))).trans
    (Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left u d) (Nat.gcd_dvd_gcd_of_dvd_left v d))

private theorem long_factor_dvd {L e s t u v f g : ℕ} {h h' x : ℤ}
    (hx : x * g = h * (t * v : ℕ) - h' * (s * u : ℕ))
    (hLe : (L * e).Coprime u) (ht : t.Coprime u) :
    u.gcd (L * e * f * x.natAbs) ∣ u.gcd f * (u.gcd h.natAbs * u.gcd v) := by
  have hxu : (↑(u.gcd x.natAbs) : ℤ) ∣ (u : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u x.natAbs)
  have hxd : (↑(u.gcd x.natAbs) : ℤ) ∣ h * (t * v : ℕ) := by
    have hd : (↑(u.gcd x.natAbs) : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_right u x.natAbs)
    have hdu : (↑(u.gcd x.natAbs) : ℤ) ∣ h' * (s * u : ℕ) := by
      rw [Nat.cast_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hxu _) _
    rw [← dvd_sub_left hdu, ← hx]
    exact dvd_mul_of_dvd_left hd _
  have hdiv := Int.natCast_dvd.mp hxd
  rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm t v, ← mul_assoc] at hdiv
  have hg := Nat.dvd_gcd (Nat.gcd_dvd_left u x.natAbs) hdiv
  rw [ht.gcd_mul_right_cancel_right] at hg
  rw [mul_assoc (L * e), mul_comm (L * e), hLe.gcd_mul_right_cancel_right]
  exact (long_mul_dvd _ _ _).trans
    (Nat.mul_dvd_mul (dvd_refl _) (hg.trans (long_mul_dvd _ _ _)))

private theorem long_sqrt_bound {m b w p q y z : ℕ}
    (hm : m ≤ b * ((p * (y * w)) * (q * (z * w)))) :
    Real.sqrt (m : ℝ) ≤ (b : ℝ) * ((y : ℝ) * z * (((p : ℝ) + q) / 2 * w)) := by
  have hs : (b : ℝ) * ((y : ℝ) * z) ≤ ((b : ℝ) * ((y : ℝ) * z)) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (b * (y * z))
  have hpq : (p : ℝ) * q ≤ (((p : ℝ) + q) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) - q)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    (m : ℝ) ≤ (b : ℝ) * ((p * (y * (w : ℝ))) * (q * (z * (w : ℝ)))) := by exact_mod_cast hm
    _ = ((b : ℝ) * ((y : ℝ) * z)) * ((p : ℝ) * q) * (w : ℝ)^2 := by ring
    _ ≤ ((b : ℝ) * ((y : ℝ) * z))^2 * (((p : ℝ) + q) / 2)^2 * (w : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hs hpq (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

private def longWeight (u v f : ℕ) : ℝ :=
  ((u.gcd f : ℝ) + v.gcd f) / 2 * (u.gcd v : ℝ)

private theorem long_sqrt_gcd {L e s t u v f g : ℕ} {h h' x : ℤ}
    (hx : x * g = h * (t * v : ℕ) - h' * (s * u : ℕ))
    (hLe : (L * e).Coprime u) (hLe' : (L * e).Coprime v)
    (hCross : (s * t).Coprime (u * v))
    (hu : 0 < u) (hv : 0 < v) (hA : 0 < L * e * f * x.natAbs) (c : ℕ) :
    Real.sqrt ((Nat.gcd (L * e * f * x.natAbs) (c * u.lcm v)) : ℝ) ≤
      (Nat.gcd (L * e * f * x.natAbs) c : ℝ) *
        ((u.gcd h.natAbs : ℝ) * v.gcd h'.natAbs * longWeight u v f) := by
  let a := L * e * f * x.natAbs
  have ht := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCross).2).1
  have hs := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCross).1).2
  have hd : a.gcd u ∣ u.gcd f * (u.gcd h.natAbs * u.gcd v) := by
    rw [Nat.gcd_comm a u]
    exact long_factor_dvd hx hLe ht
  have hd' : a.gcd v ∣ v.gcd f * (v.gcd h'.natAbs * u.gcd v) := by
    have hx' : -x * g = h' * (s * u : ℕ) - h * (t * v : ℕ) := by
      rw [neg_mul, hx, neg_sub]
    rw [Nat.gcd_comm a v, Nat.gcd_comm u v]
    simpa only [Int.natAbs_neg] using long_factor_dvd (f := f) hx' hLe' hs
  apply long_sqrt_bound
  refine Nat.le_of_dvd ?_ ((long_mul_dvd a c (u.lcm v)).trans
    (Nat.mul_dvd_mul (dvd_refl _) ((Nat.gcd_dvd_gcd_of_dvd_right a (Nat.lcm_dvd_mul u v)).trans
      ((long_mul_dvd a u v).trans (Nat.mul_dvd_mul hd hd')))))
  exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hA)
    (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hu)
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hu) (Nat.gcd_pos_of_pos_left _ hu)))
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hv)
        (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hv) (Nat.gcd_pos_of_pos_left _ hu))))

private theorem long_abs_frequency {B R D s t u v : ℕ} {h h' : ℤ}
    (hs : s ≤ 2 * R) (ht : t ≤ 2 * R) (hu : 0 < u) (hu' : u ≤ 2 * D) (hv : v ≤ 2 * D)
    (hh : h ∈ r3SignedFrequencies B) (hh' : h' ∈ r3SignedFrequencies B) :
    (dispersionSignedFrequency s t u v h h').natAbs ≤ 8 * B * R * D := by
  have hB : h.natAbs ≤ B := by
    have := mem_Icc.mp (mem_erase.mp hh).2
    omega
  have hB' : h'.natAbs ≤ B := by
    have := mem_Icc.mp (mem_erase.mp hh').2
    omega
  have hg := Nat.gcd_pos_of_pos_left v hu
  calc
    _ ≤ (dispersionSignedFrequency s t u v h h' * (u.gcd v : ℕ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ hg
    _ = (h * (t * v : ℕ) - h' * (s * u : ℕ)).natAbs := by
      rw [dispersionSignedFrequency_mul_gcd]
    _ ≤ (h * (t * v : ℕ)).natAbs + (h' * (s * u : ℕ)).natAbs := Int.natAbs_sub_le _ _
    _ ≤ B * (2 * R * (2 * D)) + B * (2 * R * (2 * D)) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.mul_le_mul hB (Nat.mul_le_mul ht hv))
        (Nat.mul_le_mul hB' (Nat.mul_le_mul hs hu'))
    _ = _ := by ring

private theorem long_c_average {N R D L e F B X s t u v f : ℕ} {h h' : ℤ}
    (hL : 0 < L) (he : 0 < e) (hf : f ∈ Icc 1 F)
    (hs : s ≤ 2 * R) (ht : t ≤ 2 * R) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ 2 * D) (hv' : v ≤ 2 * D)
    (hCross : (s * t).Coprime (u * v)) (hLe : (L * e).Coprime u) (hLe' : (L * e).Coprime v)
    (hX : 8 * L * e * F * B * R * D ≤ X)
    (hh : h ∈ r3SignedFrequencies B) (hh' : h' ∈ r3SignedFrequencies B)
    (hfreq : dispersionSignedFrequency s t u v h h' ≠ 0)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 (4 * N)) :
    (∑ c ∈ S, Real.sqrt ((Nat.gcd
      ((L : ℤ) * e * f * dispersionSignedFrequency s t u v h h').natAbs (c * u.lcm v)) : ℝ)) ≤
      4 * (N : ℝ) * r3Tau X * ((u.gcd h.natAbs : ℝ) * v.gcd h'.natAbs * longWeight u v f) := by
  let x := dispersionSignedFrequency s t u v h h'
  let a := L * e * f * x.natAbs
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL he) (mem_Icc.mp hf).1)
    (Int.natAbs_pos.mpr hfreq)
  have haX : a ≤ X := by
    calc
      a ≤ L * e * F * (8 * B * R * D) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Icc.mp hf).2)
          (long_abs_frequency hs ht hu hu' hv' hh hh')
      _ = 8 * L * e * F * B * R * D := by ring
      _ ≤ X := hX
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  calc
    _ ≤ ∑ c ∈ S, (a.gcd c : ℝ) *
        ((u.gcd h.natAbs : ℝ) * v.gcd h'.natAbs * longWeight u v f) :=
      sum_le_sum fun c _ => long_sqrt_gcd (dispersionSignedFrequency_mul_gcd h h')
        hLe hLe' hCross hu hv ha c
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold longWeight; positivity)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using long_gcd_average ha haX hS

private theorem long_signed_pair {u v X B : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huX : u ≤ X) (hvX : v ≤ X) {H : Finset (ℤ × ℤ)}
    (hH : H ⊆ r3SignedFrequencies B ×ˢ r3SignedFrequencies B) :
    (∑ h ∈ H, (u.gcd h.1.natAbs : ℝ) * v.gcd h.2.natAbs) ≤
      (2 * (B : ℝ) * r3Tau X) ^ 2 := by
  refine (sum_le_sum_of_subset_of_nonneg hH (fun _ _ _ => by positivity)).trans ?_
  rw [sum_product, sq]
  simp_rw [← mul_sum]
  rw [← sum_mul]
  exact mul_le_mul (long_signed_average hu huX B) (long_signed_average hv hvX B)
    (by positivity) (by positivity)

private theorem long_f_average {u v F X : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huX : u ≤ X) (hvX : v ≤ X) {A : Finset ℕ} (hA : A ⊆ Icc 1 F) :
    (∑ f ∈ A, longWeight u v f) ≤ (F : ℝ) * r3Tau X * (u.gcd v : ℝ) := by
  have huA := long_gcd_average hu huX hA
  have hvA := long_gcd_average hv hvX hA
  unfold longWeight
  rw [← sum_mul, ← sum_div, sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem long_p_average {R D X : ℕ} (hR : 0 < R) (hD : 0 < D) (hDX : 2 * D ≤ X)
    {P : Finset (ℕ × ℕ)} (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D)) :
    (∑ p ∈ P, ∑ q ∈ P, (p.2.gcd q.2 : ℝ)) ≤
      (2 * (R : ℝ) * (2 * (D : ℝ))) ^ 2 * r3Tau X := by
  have hsub : P ⊆ Icc 1 (2 * R) ×ˢ Icc 1 (2 * D) := by
    intro p hp
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := And.imp mem_Icc.mp mem_Icc.mp (hP _ hp)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hR.trans_le h₁, h₂⟩, mem_Icc.mpr ⟨hD.trans_le h₃, h₄⟩⟩
  have hcard : (P.card : ℝ) ≤ 2 * (R : ℝ) * (2 * (D : ℝ)) := by
    have h := card_le_card hsub
    rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hrow (p : ℕ × ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, (p.2.gcd q.2 : ℝ)) ≤ 2 * (R : ℝ) * (2 * (D : ℝ)) * r3Tau X := by
    obtain ⟨hu, hu'⟩ := mem_Icc.mp (mem_product.mp (hsub hp)).2
    have hsum := long_gcd_average hu (hu'.trans hDX)
      (S := Icc 1 (2 * D)) (U := 2 * D) (by exact Subset.rfl)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simp only [sum_product, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    rw [mul_assoc (2 * (R : ℝ))]
    push_cast at hsum ⊢
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  calc
    _ ≤ ∑ _p ∈ P, 2 * (R : ℝ) * (2 * (D : ℝ)) * r3Tau X := sum_le_sum hrow
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq, mul_assoc (2 * (R : ℝ) * (2 * (D : ℝ)))]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem long_row_average {R D F X : ℕ} (hR : 0 < R) (hD : 0 < D) (hDX : 2 * D ≤ X)
    {A : Finset ℕ} {P : Finset (ℕ × ℕ)} (hA : A ⊆ Icc 1 F)
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D)) :
    (∑ r ∈ r3PhysicalModulusRows A P, longWeight r.r₂ r.r₂' r.f) ≤
      (F : ℝ) * r3Tau X * ((2 * (R : ℝ) * (2 * (D : ℝ))) ^ 2 * r3Tau X) := by
  have hinj : Set.InjOn (fun a : ℕ × (ℕ × ℕ) × (ℕ × ℕ) =>
      (⟨a.1, a.2.1.1, a.2.2.1, a.2.1.2, a.2.2.2⟩ : DispersionModulusRow))
      ↑(A ×ˢ (P ×ˢ P)) := by
    rintro ⟨f, ⟨s,u⟩, t,v⟩ _ ⟨f', ⟨s',u'⟩, t',v'⟩ _ h
    simp only [DispersionModulusRow.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  unfold r3PhysicalModulusRows
  rw [sum_image hinj, sum_product, sum_comm, sum_product]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (F : ℝ) * r3Tau X * (p.2.gcd q.2 : ℝ) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      obtain ⟨hu, hu'⟩ := mem_Icc.mp (hP p hp).2
      obtain ⟨hv, hv'⟩ := mem_Icc.mp (hP q hq).2
      exact long_f_average (hD.trans_le hu) (hD.trans_le hv) (hu'.trans hDX) (hv'.trans hDX) hA
    _ ≤ _ := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (long_p_average hR hD hDX hP) (by positivity)

/-- Joint average of the Weil gcd factor over nonzero rows, with no loss in
the first-coordinate range or the length of the signed frequencies. -/
theorem long_gcd {N R D L e F B X : ℕ} (hN : 0 < N) (hR : 0 < R) (hD : 0 < D)
    (hL : 0 < L) (he : 0 < e)
    (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hA : A ⊆ Icc 1 F)
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hCross : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (hLe : ∀ r ∈ P, (L * e).Coprime r.2)
    (hDX : 2 * D ≤ X) (hX : 8 * L * e * F * B * R * D ≤ X) :
    (∑ r ∈ r3PhysicalModulusRows A P,
      ∑ h ∈ (r3SignedFrequencies B ×ˢ r3SignedFrequencies B).filter
        (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 ≠ 0),
        ∑ c ∈ (r5PhysU false N R e).filter
          (fun c => (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂')),
          Real.sqrt ((Nat.gcd
            ((L : ℤ) * e * r.f * dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2).natAbs
            (c * r.r₂.lcm r.r₂')) : ℝ)) ≤
      256 * (N : ℝ) * F * B ^ 2 * R ^ 2 * D ^ 2 * (r3Tau X : ℝ) ^ 5 := by
  calc
    _ ≤ ∑ r ∈ r3PhysicalModulusRows A P,
          (4 * (N : ℝ) * r3Tau X * (2 * (B : ℝ) * r3Tau X)^2) *
            longWeight r.r₂ r.r₂' r.f := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hf, hp, hq⟩ := mem_r3PhysicalModulusRows.mp hr
      obtain ⟨h₁, h₂⟩ := hP _ hp
      obtain ⟨h₁', h₂'⟩ := hP _ hq
      have hu : 0 < r.r₂ := hD.trans_le (mem_Icc.mp h₂).1
      have hv : 0 < r.r₂' := hD.trans_le (mem_Icc.mp h₂').1
      have huX : r.r₂ ≤ X := (mem_Icc.mp h₂).2.trans hDX
      have hvX : r.r₂' ≤ X := (mem_Icc.mp h₂').2.trans hDX
      have hS : (r5PhysU false N R e).filter
          (fun c => (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂')) ⊆ Icc 1 (4 * N) := by
        intro c hc
        have hc' := (mem_filter.mp (mem_filter.mp hc).1).1
        simp only [r5WSize, Bool.false_eq_true, ite_false, mul_one, mem_Icc] at hc'
        exact mem_Icc.mpr ⟨hN.trans_le hc'.1, hc'.2⟩
      calc
        _ ≤ ∑ h ∈ (r3SignedFrequencies B ×ˢ r3SignedFrequencies B).filter
              (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 ≠ 0),
              4 * (N : ℝ) * r3Tau X *
                ((r.r₂.gcd h.1.natAbs : ℝ) * r.r₂'.gcd h.2.natAbs *
                  longWeight r.r₂ r.r₂' r.f) := by
          refine sum_le_sum fun h hh => ?_
          obtain ⟨hh, hfreq⟩ := mem_filter.mp hh
          obtain ⟨hh₁, hh₂⟩ := mem_product.mp hh
          exact long_c_average hL he (hA hf) (mem_Icc.mp h₁).2 (mem_Icc.mp h₁').2 hu hv
            (mem_Icc.mp h₂).2 (mem_Icc.mp h₂').2 (hCross _ hp _ hq) (hLe _ hp) (hLe _ hq)
            hX hh₁ hh₂ hfreq hS
        _ ≤ _ := by
          rw [← mul_sum, ← sum_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (long_signed_pair hu hv huX hvX (filter_subset _ _)) (by positivity))
            (by unfold longWeight; positivity)
    _ ≤ (4 * (N : ℝ) * r3Tau X * (2 * (B : ℝ) * r3Tau X)^2) *
        ((F : ℝ) * r3Tau X * ((2 * (R : ℝ) * (2 * (D : ℝ))) ^ 2 * r3Tau X)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (long_row_average hR hD hDX hA hP) (by positivity)
    _ = _ := by ring

end FIGold
