import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales

/-! Choose the cyclic prime by Bertrand's postulate.  The two pigeonhole
coordinates are the wheel residue and the short interval number. -/

noncomputable section
namespace ShortAP
open Filter Finset
open scoped Classical

variable {X A : ℕ}

private theorem scale_factor (hL : 1 ≤ L X) (h6 : 6 ∣ W X) :
    (100 * W X)^10 ≤ L X := by
  have hw : 2 ≤ W X := (by decide : 2 ≤ 6).trans (Nat.le_of_dvd (W_pos _) h6)
  have ht : 100 ≤ W X ^ 7 := (by decide : 100 ≤ 2^7).trans (Nat.pow_le_pow_left hw 7)
  calc
    _ ≤ (W X ^ 7 * W X)^10 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ht) _
    _ = W X ^ 80 := by rw [← pow_succ, ← pow_mul]
    _ ≤ _ := W_pow_le_L hL

theorem select_prime (hL : 1 ≤ L X) (h6 : 6 ∣ W X) :
    ∃ q, Nat.Prime q ∧ L X ^ 59 ≤ q ^ 10 ∧ 20 * q * W X ≤ H X := by
  let B := 100 * W X
  have hb : 0 < B := Nat.mul_pos (by decide) (W_pos X)
  have h10 : B ^ 10 ≤ L X := scale_factor hL h6
  have hBH : B ≤ H X := ((Nat.le_self_pow (by decide : 10 ≠ 0) _).trans h10).trans
    (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  obtain ⟨q,hq,hq₁,hq₂⟩ := Nat.exists_prime_lt_and_le_two_mul (H X / B)
    (Nat.div_pos hBH hb).ne'
  refine ⟨q,hq,?_,?_⟩
  · have hxl : H X < q * B := (Nat.div_lt_iff_lt_mul hb).mp hq₁
    apply Nat.le_of_mul_le_mul_right _ hL
    calc
      _ = H X ^ 10 := by rw [H, ← pow_succ, ← pow_mul]
      _ ≤ (q * B)^10 := Nat.pow_le_pow_left hxl.le _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ h10
  · have hqh := (Nat.mul_le_mul_right B hq₂).trans
      ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)))
    change q * (100 * W X) ≤ _ at hqh
    rw [mul_left_comm] at hqh
    rw [mul_assoc]
    omega

private def labels (X : ℕ) : Finset (ℕ × ℕ) := range (W X) ×ˢ range 201

private def code (X N : ℕ) : ℕ × ℕ := (N % W X, N / (X / 100 + 1))

private theorem code_mem {N : ℕ} (hN : N ∈ bad X) : code X N ∈ labels X := by
  have hm := (mem_Icc.mp (mem_filter.mp hN).1).2
  refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (W_pos X)), mem_range.mpr ?_⟩
  change N / (X / 100 + 1) < 201
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

private theorem narrow_code {m n : ℕ} (h : code X m = code X n) : m ≤ n + X / 100 := by
  have he : m / (X / 100 + 1) = n / (X / 100 + 1) := congrArg Prod.snd h
  have hm := Nat.lt_div_mul_add (a:=m) (b:=X / 100 + 1) (by omega)
  rw [he] at hm
  exact Nat.le_of_lt_succ (by have := Nat.div_mul_le_self n (X / 100 + 1); omega)

private theorem size_bound (hL : 201 ≤ L X)
    (hb : (X:ℝ) < ((bad X).card:ℝ)*(L X : ℝ)^A) :
    (labels X).card • ((X:ℝ)/(L X:ℝ)^(A+2)) ≤ ((bad X).card:ℝ) := by
  have hl : 1 ≤ L X := by omega
  have hp : 0 < (L X : ℝ) := by exact_mod_cast (show 0 < L X from hl)
  have ht : ((labels X).card:ℝ) ≤ (L X:ℝ)^2 := by
    rw [labels, card_product, card_range, card_range, sq]
    exact_mod_cast Nat.mul_le_mul (W_le_L hl) hL
  rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity), pow_add, ← mul_assoc]
  exact (mul_comm _ _).le.trans (mul_le_mul hb.le ht (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _)))

theorem select_bad (A : ℕ) : ∀ᶠ X : ℕ in atTop,
    (X:ℝ) < ((bad X).card:ℝ)*(L X : ℝ)^A →
      ∃ q a b N₀ E, Sample X A q a b N₀ E ∧ E ⊆ bad X := by
  filter_upwards [L_tendsto.eventually (eventually_ge_atTop 201),
    eventually_six_dvd_W, eventually_ge_atTop 1] with X hL h6 hX hb
  have hn : (labels X).Nonempty := (nonempty_range_iff.mpr (W_pos X).ne').product
    (nonempty_range_iff.mpr (by decide : 201 ≠ 0))
  obtain ⟨c,-,hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s:=bad X) (t:=labels X) (f:=code X) (fun _ h => code_mem h) hn (size_bound hL hb)
  let E := (bad X).filter fun N => code X N = c
  have hl : 0 < (L X:ℝ) := by exact_mod_cast (show 0 < L X by omega)
  have hmany : (X:ℝ) ≤ (E.card : ℝ) * (L X:ℝ)^(A+2) := (div_le_iff₀ (by positivity)).mp hc
  have hne : E.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((by positivity : 0 < (X:ℝ)/(L X:ℝ)^(A+2)).trans_le hc))
  let N₀ := E.min' hne
  have hn₀ : N₀ ∈ E := min'_mem E hne
  have hsub : E ⊆ bad X := filter_subset _ _
  obtain ⟨hN, hev,-⟩ := mem_filter.mp (hsub hn₀)
  let a := N₀ % W X
  have he : Even a := by
    rw [even_iff_two_dvd]
    exact (Nat.dvd_mod_iff (dvd_trans (by decide : 2 ∣ 6) h6)).mpr (even_iff_two_dvd.mp hev)
  have hu := FixedCluster.wheelShifts_card 1 (D X) a he
  have hw : 0 < (FixedCluster.wheelShifts 1 (D X) a).card :=
    Nat.pos_of_mul_pos_right ((W_pos X).trans_le hu)
  obtain ⟨b,hb'⟩ := card_pos.mp hw
  obtain ⟨q,hq,hlo,hhi⟩ := select_prime (by omega : 1 ≤ L X) h6
  have hcode (N : ℕ) (h : N ∈ E) : code X N = code X N₀ :=
    (mem_filter.mp h).2.trans (mem_filter.mp hn₀).2.symm
  refine ⟨q,a,b,N₀,E,⟨hq,hlo,hhi,hmany,hne,(mem_Icc.mp hN).1,(mem_Icc.mp hN).2,
    ?_,?_,?_,he,hb'⟩,hsub⟩
  · exact fun _ h => (mem_filter.mp (hsub h)).1
  · exact fun _ h => mem_Icc.mpr ⟨min'_le _ _ h,narrow_code (hcode _ h)⟩
  · exact fun N h => congrArg Prod.fst (hcode N h)

end ShortAP
