import Mathlib

theorem Conjectures.Goldbach.FixedEvenFixedTargetProgressionLabelCap : (by
  classical
  exact ∀ (N Y M₀ D H J : ℕ),
    0 < N → 0 < Y → 0 < D → 0 < H → Y ≤ M₀ → M₀+(H-1)*D ≤ 2*Y →
    let g := Nat.gcd M₀ D
    let A := (Finset.Icc 1 J).filter (fun k : ℕ =>
      ∃ t ∈ Finset.range H, k*(M₀+t*D) = N)
    A.card ≤ H ∧ A.card ≤ J ∧ A.card ≤ N.divisors.card ∧
      (A.card : ℝ) ≤ 1 + 2*(J : ℝ)*(g : ℝ)*(H : ℝ)/(Y : ℝ)) := by
  intro N Y M D H J hn hy hd hh hym _
  let g := Nat.gcd M D
  let A := (Finset.Icc 1 J).filter (fun k => ∃ t ∈ Finset.range H, k*(M+t*D) = N)
  have hp : 0 < g := Nat.gcd_pos_of_pos_left D (by omega)
  have data (a : ℕ) (ha : a ∈ A) : a ≤ J ∧ ∃ i < H, a * (M+i*D) = N := by
    obtain ⟨hl, i, hi, h⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_Icc.mp hl).2, i, Finset.mem_range.mp hi, h⟩
  have gap (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hlt : a < b) :
      a*g + D ≤ b*g := by
    obtain ⟨_, i, _, hi⟩ := data a ha
    obtain ⟨_, j, _, hj⟩ := data b hb
    have eq : (b-a)*M + b*j*D = a*i*D := by
      rw [Nat.sub_mul]
      have he := hi.trans hj.symm
      simp only [mul_add, ← mul_assoc] at he
      have := Nat.mul_le_mul_right M hlt.le
      omega
    have dv : D ∣ (b-a)*M := by
      apply (Nat.dvd_add_iff_left (dvd_mul_left D (b*j))).mpr
      rw [eq]
      exact dvd_mul_left _ _
    have dv' := Nat.dvd_gcd dv (dvd_mul_left D (b-a))
    rw [Nat.gcd_mul_left] at dv'
    have bd := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hlt) hp) dv'
    rw [Nat.sub_mul] at bd
    omega
  have pack (s : Finset ℕ) : s ⊆ A → s.Nonempty →
      ∃ a ∈ s, ∃ b ∈ s, (s.card - 1)*D + a*g ≤ b*g := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert x s hx ih =>
      intro sub _
      have hnmem : x ∉ s := fun h => (hx x h).false
      have hs : s ⊆ A := (Finset.subset_insert _ _).trans sub
      rcases s.eq_empty_or_nonempty with rfl | ne
      · simp
      obtain ⟨a,ha,b,hb,h⟩ := ih hs ne
      refine ⟨a, Finset.mem_insert_of_mem ha, x, Finset.mem_insert_self _ _, ?_⟩
      rw [Finset.card_insert_of_notMem hnmem, Nat.add_sub_cancel]
      have h1 := gap b x (hs hb) (sub (Finset.mem_insert_self _ _)) (hx b hb)
      have h2 : (s.card-1)*D + D = s.card*D := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left D (Finset.card_pos.mpr ne))]
      omega
  change A.card ≤ H ∧ A.card ≤ J ∧ A.card ≤ N.divisors.card ∧
    (A.card : ℝ) ≤ 1 + 2*(J : ℝ)*(g : ℝ)*(H : ℝ)/(Y : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let f := fun t : ℕ => N / (M+t*D)
    have sub : A ⊆ (Finset.range H).image f := by
      intro a ha
      obtain ⟨_, i, hi, he⟩ := data a ha
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      unfold f
      rw [← he, Nat.mul_div_cancel _ (by omega : 0 < M+i*D)]
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range H).le)
  · simpa using Finset.card_le_card (show A ⊆ Finset.Icc 1 J from Finset.filter_subset _ _)
  · apply Finset.card_le_card
    intro a ha
    obtain ⟨_, i, _, he⟩ := data a ha
    exact Nat.mem_divisors.mpr ⟨⟨M+i*D, he.symm⟩, hn.ne'⟩
  · rcases A.eq_empty_or_nonempty with he | ne
    · rw [he, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨a, ha, b, hb, hgap⟩ := pack A (by rfl) ne
    obtain ⟨haj, i, hi, he⟩ := data a ha
    obtain ⟨_, j, _, hf⟩ := data b hb
    have lo : b*M ≤ a*M + J*H*D := by
      calc
        b*M ≤ b*(M+j*D) := Nat.mul_le_mul_left _ (by omega)
        _ = a*M + a*i*D := by rw [hf, ← he]; ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul haj hi.le)) _
    have nat : (A.card-1)*Y ≤ J*g*H := by
      apply Nat.le_of_mul_le_mul_right _ hd
      calc
        (A.card-1)*Y*D ≤ (A.card-1)*M*D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hym)
        _ ≤ J*g*H*D := by
          have t := Nat.mul_le_mul_right M hgap
          have u := Nat.mul_le_mul_right g lo
          nlinarith only [t,u]
    have re : ((A.card:ℝ)-1)*Y ≤ (J:ℝ)*g*H := by
      have hc := Finset.card_pos.mpr ne
      have hcast : (((A.card-1 : ℕ):ℝ))*Y ≤ (J:ℝ)*g*H := by exact_mod_cast nat
      simpa [Nat.cast_sub hc] using hcast
    apply sub_le_iff_le_add'.mp
    apply (le_div_iff₀ (by positivity : (0:ℝ) < Y)).mpr
    nlinarith [show (0:ℝ) ≤ (J:ℝ)*g*H by positivity]
