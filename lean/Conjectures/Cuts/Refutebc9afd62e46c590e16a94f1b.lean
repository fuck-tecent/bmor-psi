import Mathlib
import Main

open Finset

namespace TypeaA

noncomputable def cw (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

noncomputable def cF (F : Fin 7 → ℕ) : ℝ := ∏ i, cw (F i)

def Pset (y : ℕ) : Finset (Fin 7 → ℕ) := Fintype.piFinset (fun _ => Icc 1 y)

noncomputable def Esum (y : ℕ) : ℝ :=
  ∑ F ∈ Pset y, ∑ G ∈ Pset y, if ∏ i, F i = ∏ i, G i then cF F * cF G else 0

def Aset (z M : ℕ) : Finset ℕ := (Icc 1 z).filter (fun a => Nat.Coprime a M)

noncomputable def SA (z M : ℕ) : ℝ := ∑ a ∈ Aset z M, ((a : ℝ))⁻¹

def Hset (z M : ℕ) : Finset (Fin 7 × Fin 7 → ℕ) := Fintype.piFinset (fun _ => Aset z M)

def Good (h : Fin 7 × Fin 7 → ℕ) : Prop := ∀ c c', c ≠ c' → Nat.Coprime (h c) (h c')

instance : DecidablePred Good := fun h => by unfold Good; infer_instance

noncomputable def wt (h : Fin 7 × Fin 7 → ℕ) : ℝ := ∏ c, ((h c : ℝ))⁻¹

def rowp (h : Fin 7 × Fin 7 → ℕ) (i : Fin 7) : ℕ := ∏ j, h (i, j)

def colp (h : Fin 7 × Fin 7 → ℕ) (j : Fin 7) : ℕ := ∏ i, h (i, j)

noncomputable def ind (p : (Fin 7 × Fin 7) × (Fin 7 × Fin 7)) (d : ℕ) (h : Fin 7 × Fin 7 → ℕ) : ℝ :=
  (if d ∣ h p.1 then 1 else 0) * (if d ∣ h p.2 then 1 else 0)

lemma abel_id (a : ℕ → ℂ) (c : ℕ → ℂ) (y : ℕ) :
    ∑ n ∈ Icc 1 y, a n * c n =
      (∑ n ∈ Icc 1 y, a n) * c y + ∑ Y ∈ range y, (∑ n ∈ Icc 1 Y, a n) * (c Y - c (Y + 1)) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_range_succ, ih]
    ring

lemma sqrt_step (Y : ℕ) :
    Real.sqrt Y * ((Real.sqrt Y)⁻¹ - (Real.sqrt ((Y + 1 : ℕ) : ℝ))⁻¹) ≤ (((Y + 1 : ℕ) : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  · have hs : 0 < Real.sqrt Y := Real.sqrt_pos.2 (by exact_mod_cast hY)
    have hu : 0 < Real.sqrt ((Y + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hs2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt (by positivity)
    have hu2 : Real.sqrt ((Y + 1 : ℕ) : ℝ) ^ 2 = ((Y + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hsu : Real.sqrt Y ≤ Real.sqrt ((Y + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    set s := Real.sqrt Y
    set u := Real.sqrt ((Y + 1 : ℕ) : ℝ)
    rw [← hu2]
    have key : u ^ 2 - s * u ≤ 1 := by
      have : u ^ 2 = s ^ 2 + 1 := by rw [hu2, hs2]; push_cast; ring
      nlinarith
    calc s * (s⁻¹ - u⁻¹) = (u ^ 2 - s * u) / u ^ 2 := by field_simp
      _ ≤ 1 / u ^ 2 := by gcongr
      _ = (u ^ 2)⁻¹ := one_div _

lemma harm_cast (y : ℕ) : ∑ Y ∈ range y, (((Y + 1 : ℕ) : ℝ))⁻¹ = (harmonic y : ℝ) := by
  simp [harmonic]

lemma abel_bound (a : ℕ → ℂ) (B : ℝ) (y : ℕ) (hy : 1 ≤ y)
    (h : ∀ Y, 1 ≤ Y → Y ≤ y → ‖∑ n ∈ Icc 1 Y, a n‖ ≤ B * Real.sqrt Y) :
    ‖∑ n ∈ Icc 1 y, a n * (((Real.sqrt n)⁻¹ : ℝ) : ℂ)‖ ≤ B * (2 + Real.log y) := by
  have hB : 0 ≤ B := by
    have := h 1 le_rfl hy
    simp at this
    exact le_trans (norm_nonneg _) this
  rw [abel_id]
  have h0 : ∀ Y ∈ range y, ‖(∑ n ∈ Icc 1 Y, a n) * ((((Real.sqrt Y)⁻¹ : ℝ) : ℂ) -
      (((Real.sqrt ((Y + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤ B * (((Y + 1 : ℕ) : ℝ))⁻¹ := by
    intro Y hY
    rw [mem_range] at hY
    rcases Nat.eq_zero_or_pos Y with rfl | hYp
    · simp; positivity
    · rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      · calc _ ≤ (B * Real.sqrt Y) * ((Real.sqrt Y)⁻¹ - (Real.sqrt ((Y + 1 : ℕ) : ℝ))⁻¹) :=
              mul_le_mul_of_nonneg_right (h Y hYp hY.le) ?_
          _ = B * (Real.sqrt Y * ((Real.sqrt Y)⁻¹ - (Real.sqrt ((Y + 1 : ℕ) : ℝ))⁻¹)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_step Y) hB
        rw [sub_nonneg]
        apply inv_anti₀ (Real.sqrt_pos.2 (by exact_mod_cast hYp))
        exact Real.sqrt_le_sqrt (by push_cast; linarith)
      · rw [sub_nonneg]
        apply inv_anti₀ (Real.sqrt_pos.2 (by exact_mod_cast hYp))
        exact Real.sqrt_le_sqrt (by push_cast; linarith)
  have h1 : ‖(∑ n ∈ Icc 1 y, a n) * (((Real.sqrt y)⁻¹ : ℝ) : ℂ)‖ ≤ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 (by exact_mod_cast hy)
    calc _ ≤ (B * Real.sqrt y) * (Real.sqrt y)⁻¹ :=
          mul_le_mul_of_nonneg_right (h y hy le_rfl) (by positivity)
      _ = B := by field_simp
  have h2 := norm_sum_le_of_le (range y) h0
  rw [← mul_sum, harm_cast] at h2
  have h3 := harmonic_le_one_add_log y
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ B + B * (harmonic y : ℝ) := add_le_add h1 h2
    _ ≤ B + B * (1 + Real.log y) := by gcongr
    _ = _ := by ring

lemma pow_expand (s : Finset ℕ) (g : ℕ → ℂ) :
    (∑ n ∈ s, g n) ^ 7 = ∑ F ∈ Fintype.piFinset (fun _ : Fin 7 => s), ∏ i, g (F i) := by
  rw [← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma star_unit (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (a : ZMod r) (ha : IsUnit a) :
    star (χ a) = χ a⁻¹ := by
  have h1 : χ a * χ a⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
  have hn : ‖χ a‖ = 1 := DirichletCharacter.unit_norm_eq_one χ ha.unit
  have : star (χ a) * χ a = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  calc star (χ a) = star (χ a) * (χ a * χ a⁻¹) := by rw [h1, mul_one]
    _ = χ a⁻¹ := by rw [← mul_assoc, this, one_mul]

lemma prod_le_of_mem {y : ℕ} {F : Fin 7 → ℕ} (hF : F ∈ Pset y) : 1 ≤ ∏ i, F i ∧ ∏ i, F i ≤ y ^ 7 := by
  simp only [Pset, Fintype.mem_piFinset, mem_Icc] at hF
  constructor
  · exact Finset.one_le_prod (fun i _ => (hF i).1)
  · have := Finset.prod_le_pow_card (univ : Finset (Fin 7)) F y (fun i _ => (hF i).2)
    simpa using this

lemma f_prod (f : ℕ → ℂ) (h1 : f 1 = 1) (hm : ∀ m n : ℕ, f (m * n) = f m * f n)
    (F : Fin 7 → ℕ) : f (∏ i, F i) = ∏ i, f (F i) := by
  let fh : ℕ →* ℂ := { toFun := f, map_one' := h1, map_mul' := hm }
  exact map_prod fh F univ

lemma moment (f : ℕ → ℂ) (h1 : f 1 = 1) (hm : ∀ m n : ℕ, f (m * n) = f m * f n)
    (hn : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) (r : ℕ) (hr : r.Prime) (y : ℕ) (hyr : y ^ 7 < r) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    ∑ ψ : DirichletCharacter ℂ r,
      ‖∑ n ∈ Icc 1 y, f n * ψ (n : ZMod r) * ((cw n : ℝ) : ℂ)‖ ^ 14 = (r.totient : ℝ) * Esum y := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have hT : ∀ ψ : DirichletCharacter ℂ r,
      ((‖∑ n ∈ Icc 1 y, f n * ψ (n : ZMod r) * ((cw n : ℝ) : ℂ)‖ ^ 14 : ℝ) : ℂ) =
      ∑ F ∈ Pset y, ∑ G ∈ Pset y, (f (∏ i, F i) * star (f (∏ i, G i)) * ((cF F * cF G : ℝ) : ℂ)) *
        (ψ ((∏ i, G i : ℕ) : ZMod r)⁻¹ * ψ ((∏ i, F i : ℕ) : ZMod r)) := by
    intro ψ
    set T := ∑ n ∈ Icc 1 y, f n * ψ (n : ZMod r) * ((cw n : ℝ) : ℂ)
    have e1 : T ^ 7 = ∑ F ∈ Pset y, f (∏ i, F i) * ψ ((∏ i, F i : ℕ) : ZMod r) * ((cF F : ℝ) : ℂ) := by
      rw [pow_expand]
      apply sum_congr rfl
      intro F _
      rw [prod_mul_distrib, prod_mul_distrib, f_prod f h1 hm, Nat.cast_prod, map_prod, cF,
        Complex.ofReal_prod]
    have e2 : ((‖T‖ ^ 14 : ℝ) : ℂ) = T ^ 7 * star (T ^ 7) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
      push_cast; ring
    rw [e2, e1, star_sum, sum_mul_sum]
    apply sum_congr rfl; intro F hF
    apply sum_congr rfl; intro G hG
    have hGu : IsUnit ((∏ i, G i : ℕ) : ZMod r) := by
      rw [isUnit_iff_ne_zero]
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := prod_le_of_mem hG
      have := Nat.le_of_dvd (by omega) h0
      omega
    rw [star_mul, star_mul, star_unit r ψ _ hGu, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [sum_congr rfl (fun ψ _ => hT ψ)]
  rw [sum_comm]
  rw [Esum, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl; intro F hF
  rw [sum_comm, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl; intro G hG
  rw [← mul_sum]
  have hGu : IsUnit ((∏ i, G i : ℕ) : ZMod r) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := prod_le_of_mem hG
    have := Nat.le_of_dvd (by omega) h0
    omega
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hGu]
  have hFr := prod_le_of_mem hF
  have hGr := prod_le_of_mem hG
  have iff : ((∏ i, G i : ℕ) : ZMod r) = ((∏ i, F i : ℕ) : ZMod r) ↔ ∏ i, F i = ∏ i, G i := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact eq_comm
  by_cases hFG : ∏ i, F i = ∏ i, G i
  · rw [if_pos (iff.2 hFG), if_pos hFG, ← hFG]
    have : f (∏ i, F i) * star (f (∏ i, F i)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn _ hFr.1]; simp
    rw [this]; push_cast; ring
  · rw [if_neg (fun h => hFG (iff.1 h)), if_neg hFG]; simp

lemma gcd_rc (h : Fin 7 × Fin 7 → ℕ) (hg : Good h) (i j : Fin 7) :
    Nat.gcd (rowp h i) (colp h j) = h (i, j) := by
  rw [rowp, colp, ← mul_prod_erase univ (fun j' => h (i, j')) (mem_univ j),
    ← mul_prod_erase univ (fun i' => h (i', j)) (mem_univ i), Nat.gcd_mul_left]
  rw [Nat.Coprime.gcd_eq_one ?_, mul_one]
  apply Nat.Coprime.prod_left; intro j' hj'
  apply Nat.Coprime.prod_right; intro i' hi'
  apply hg
  intro heq
  simp only [Prod.mk.injEq] at heq
  exact (mem_erase.1 hi').1 heq.1.symm

lemma cF_eq (F : Fin 7 → ℕ) : cF F = (Real.sqrt ((∏ i, F i : ℕ) : ℝ))⁻¹ := by
  rw [cF, Nat.cast_prod, Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg _), ← prod_inv_distrib]
  rfl

lemma prod_rowp (h : Fin 7 × Fin 7 → ℕ) : ∏ i, rowp h i = ∏ c, h c := by
  rw [Fintype.prod_prod_type]; rfl

lemma prod_colp (h : Fin 7 × Fin 7 → ℕ) : ∏ j, colp h j = ∏ c, h c := by
  rw [Fintype.prod_prod_type]; unfold colp; exact prod_comm

lemma E_lower (z M : ℕ) :
    ∑ h ∈ (Hset z M).filter Good, wt h ≤ Esum (z ^ 7) := by
  classical
  let φ : (Fin 7 → ℕ) × (Fin 7 → ℕ) → ℝ := fun x =>
    if ∏ i, x.1 i = ∏ i, x.2 i then cF x.1 * cF x.2 else 0
  let Φ : (Fin 7 × Fin 7 → ℕ) → (Fin 7 → ℕ) × (Fin 7 → ℕ) := fun h => (rowp h, colp h)
  have hE : Esum (z ^ 7) = ∑ x ∈ Pset (z ^ 7) ×ˢ Pset (z ^ 7), φ x := by
    rw [Esum, sum_product]
  have hw : ∀ h ∈ (Hset z M).filter Good, wt h = φ (Φ h) := by
    intro h _
    simp only [φ, Φ]
    rw [prod_rowp, prod_colp, if_pos rfl, cF_eq, cF_eq, prod_rowp, prod_colp, wt, prod_inv_distrib,
      ← Nat.cast_prod, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hinj : Set.InjOn Φ ((Hset z M).filter Good) := by
    intro h hh h' hh' heq
    simp only [Φ, Prod.mk.injEq] at heq
    funext c
    obtain ⟨i, j⟩ := c
    rw [← gcd_rc h (mem_filter.1 hh).2 i j, ← gcd_rc h' (mem_filter.1 hh').2 i j, heq.1, heq.2]
  have hsub : ((Hset z M).filter Good).image Φ ⊆ Pset (z ^ 7) ×ˢ Pset (z ^ 7) := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    have hA : ∀ c, 1 ≤ h c ∧ h c ≤ z := by
      intro c
      have := (mem_filter.1 hh).1
      simp only [Hset, Fintype.mem_piFinset, Aset, mem_filter, mem_Icc] at this
      exact (this c).1
    simp only [Φ, mem_product, Pset, Fintype.mem_piFinset, mem_Icc]
    refine ⟨fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
    · exact Finset.one_le_prod (fun j _ => (hA (i, j)).1)
    · have := Finset.prod_le_pow_card (univ : Finset (Fin 7)) (fun j => h (i, j)) z (fun j _ => (hA (i, j)).2)
      simpa [rowp] using this
    · exact Finset.one_le_prod (fun i _ => (hA (i, j)).1)
    · have := Finset.prod_le_pow_card (univ : Finset (Fin 7)) (fun i => h (i, j)) z (fun i _ => (hA (i, j)).2)
      simpa [colp] using this
  have hnn : ∀ x ∈ Pset (z ^ 7) ×ˢ Pset (z ^ 7), x ∉ ((Hset z M).filter Good).image Φ → 0 ≤ φ x := by
    intro x _ _
    simp only [φ]
    split_ifs
    · rw [cF, cF]; apply mul_nonneg <;> apply prod_nonneg <;> intro i _ <;> unfold cw <;> positivity
    · exact le_rfl
  rw [sum_congr rfl hw, ← sum_image hinj, hE]
  exact sum_le_sum_of_subset_of_nonneg hsub hnn

lemma sum_div_le (z M d : ℕ) (hd : 0 < d) :
    ∑ a ∈ Aset z M, (if d ∣ a then ((a : ℝ))⁻¹ else 0) ≤ ((d : ℝ))⁻¹ * SA z M := by
  classical
  rw [← sum_filter]
  set s := (Aset z M).filter (fun a => d ∣ a)
  have e1 : ∑ a ∈ s, ((a : ℝ))⁻¹ = ∑ a ∈ s, ((d : ℝ))⁻¹ * (((a / d : ℕ) : ℝ))⁻¹ := by
    apply sum_congr rfl
    intro a ha
    obtain ⟨k, rfl⟩ := (mem_filter.1 ha).2
    rw [Nat.mul_div_cancel_left k hd]; push_cast; rw [mul_inv]
  rw [e1, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hinj : Set.InjOn (fun a => a / d) s := by
    intro a ha a' ha' heq
    obtain ⟨k, rfl⟩ := (mem_filter.1 ha).2
    obtain ⟨k', rfl⟩ := (mem_filter.1 ha').2
    simp only [Nat.mul_div_cancel_left _ hd] at heq
    rw [heq]
  rw [← sum_image (s := s) (g := fun a : ℕ => a / d) (f := fun b : ℕ => ((b : ℝ))⁻¹) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    have ha1 := mem_filter.1 ha
    obtain ⟨k, rfl⟩ := ha1.2
    have ha2 := ha1.1
    simp only [Aset, mem_filter, mem_Icc] at ha2 ⊢
    rw [Nat.mul_div_cancel_left k hd]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at ha2
      · exact h0
    · calc k ≤ d * k := Nat.le_mul_of_pos_left k hd
        _ ≤ z := ha2.1.2
    · exact Nat.Coprime.coprime_dvd_left (dvd_mul_left k d) ha2.2
  · intro b _ _; positivity

lemma total_sum (z M : ℕ) : ∑ h ∈ Hset z M, wt h = SA z M ^ 49 := by
  rw [Hset, SA]
  simp only [wt]
  rw [← prod_univ_sum (t := fun _ => Aset z M) (f := fun _ a => ((a : ℝ))⁻¹)]
  simp

lemma pair_sum (z M d : ℕ) (hd : 0 < d) (c c' : Fin 7 × Fin 7) (hcc : c ≠ c') :
    ∑ h ∈ Hset z M, wt h * ind (c, c') d h ≤ SA z M ^ 49 * ((d : ℝ) ^ 2)⁻¹ := by
  classical
  let g : Fin 7 × Fin 7 → ℕ → ℝ := fun e a =>
    ((a : ℝ))⁻¹ * (if e = c then (if d ∣ a then 1 else 0) else 1) *
      (if e = c' then (if d ∣ a then 1 else 0) else 1)
  have e1 : ∀ h, wt h * ind (c, c') d h = ∏ e, g e (h e) := by
    intro h
    simp only [g, prod_mul_distrib, wt, ind]
    rw [prod_ite_eq' univ c (fun e => if d ∣ h e then (1 : ℝ) else 0),
      prod_ite_eq' univ c' (fun e => if d ∣ h e then (1 : ℝ) else 0)]
    simp only [mem_univ, if_true]
    ring
  rw [sum_congr rfl (fun h _ => e1 h), Hset, ← prod_univ_sum (t := fun _ => Aset z M) (f := g)]
  have hle : ∀ e ∈ (univ : Finset (Fin 7 × Fin 7)), ∑ a ∈ Aset z M, g e a ≤
      SA z M * ((if e = c then ((d : ℝ))⁻¹ else 1) * (if e = c' then ((d : ℝ))⁻¹ else 1)) := by
    intro e _
    by_cases h1 : e = c
    · have h2 : e ≠ c' := fun h => hcc (h1 ▸ h)
      simp only [g, h1, if_true, if_neg (h1 ▸ h2), mul_one]
      rw [mul_comm]
      calc _ = ∑ a ∈ Aset z M, (if d ∣ a then ((a : ℝ))⁻¹ else 0) := by
              apply sum_congr rfl; intro a _; split_ifs <;> simp
        _ ≤ _ := sum_div_le z M d hd
    · by_cases h2 : e = c'
      · simp only [g, h2, if_true, if_neg (fun h => h1 (h2 ▸ h)), mul_one, one_mul]
        rw [mul_comm]
        calc _ = ∑ a ∈ Aset z M, (if d ∣ a then ((a : ℝ))⁻¹ else 0) := by
                apply sum_congr rfl; intro a _; split_ifs <;> simp
          _ ≤ _ := sum_div_le z M d hd
      · simp only [g, if_neg h1, if_neg h2, mul_one]
        rfl
  have hnn : ∀ e ∈ (univ : Finset (Fin 7 × Fin 7)), 0 ≤ ∑ a ∈ Aset z M, g e a := by
    intro e _
    apply sum_nonneg; intro a _
    simp only [g]
    apply mul_nonneg; apply mul_nonneg
    · positivity
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  calc _ ≤ ∏ e, SA z M * ((if e = c then ((d : ℝ))⁻¹ else 1) * (if e = c' then ((d : ℝ))⁻¹ else 1)) :=
        Finset.prod_le_prod₀ hnn hle
    _ = SA z M ^ 49 * ((d : ℝ) ^ 2)⁻¹ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ c (fun _ => ((d : ℝ))⁻¹),
          prod_ite_eq' univ c' (fun _ => ((d : ℝ))⁻¹)]
        simp only [mem_univ, if_true, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]
        ring

lemma good_lower (z M P0 : ℕ) (hM : ∀ d, 0 < d → d ≤ P0 → d ∣ M) (hP0 : 9408 ≤ P0) :
    SA z M ^ 49 / 2 ≤ ∑ h ∈ (Hset z M).filter Good, wt h := by
  classical
  set D := Ioo P0 (z + 1)
  set Q := (univ : Finset (Fin 7 × Fin 7)).offDiag
  let N : (Fin 7 × Fin 7 → ℕ) → ℝ := fun h => ∑ p ∈ Q, ∑ d ∈ D, ind p d h
  have hind : ∀ p d h, 0 ≤ ind p d h := by
    intro p d h; unfold ind; apply mul_nonneg <;> split_ifs <;> norm_num
  have hwt : ∀ h, 0 ≤ wt h := by
    intro h; unfold wt; apply prod_nonneg; intro c _; positivity
  have hbad : ∀ h ∈ Hset z M, ¬ Good h → 1 ≤ N h := by
    intro h hh hg
    simp only [Good, not_forall] at hg
    obtain ⟨c, c', hcc, hcop⟩ := hg
    have hA : ∀ e, (1 ≤ h e ∧ h e ≤ z) ∧ Nat.Coprime (h e) M := by
      intro e
      simp only [Hset, Fintype.mem_piFinset, Aset, mem_filter, mem_Icc] at hh
      exact hh e
    set d := Nat.gcd (h c) (h c')
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (hA c).1.1
    have hd1 : d ≠ 1 := hcop
    have hdc : d ∣ h c := Nat.gcd_dvd_left _ _
    have hdc' : d ∣ h c' := Nat.gcd_dvd_right _ _
    have hdz : d ≤ z := le_trans (Nat.le_of_dvd (hA c).1.1 hdc) (hA c).1.2
    have hdP : P0 < d := by
      by_contra hcon
      have h1 := hM d hdpos (not_lt.1 hcon)
      have h2 := Nat.Coprime.coprime_dvd_left hdc (hA c).2
      exact hd1 (Nat.Coprime.eq_one_of_dvd h2 h1)
    have hdD : d ∈ D := by simp only [D, mem_Ioo]; omega
    have hpQ : (c, c') ∈ Q := by simp [Q, hcc]
    have hone : ind (c, c') d h = 1 := by simp [ind, hdc, hdc']
    calc (1 : ℝ) = ind (c, c') d h := hone.symm
      _ ≤ ∑ d ∈ D, ind (c, c') d h := single_le_sum (fun d _ => hind _ d h) hdD
      _ ≤ N h := single_le_sum (f := fun p => ∑ d ∈ D, ind p d h)
            (fun p _ => sum_nonneg (fun d _ => hind p d h)) hpQ
  have hsplit := sum_filter_add_sum_filter_not (Hset z M) Good wt
  have hbadsum : ∑ h ∈ (Hset z M).filter (fun h => ¬ Good h), wt h ≤ ∑ h ∈ Hset z M, wt h * N h := by
    calc _ ≤ ∑ h ∈ (Hset z M).filter (fun h => ¬ Good h), wt h * N h := by
          apply sum_le_sum; intro h hh
          have := hbad h (mem_filter.1 hh).1 (mem_filter.1 hh).2
          exact le_mul_of_one_le_right (hwt h) this
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro h _ _
          exact mul_nonneg (hwt h) (sum_nonneg (fun p _ => sum_nonneg (fun d _ => hind p d h)))
  have hWN : ∑ h ∈ Hset z M, wt h * N h ≤ 2352 * (2 / ((P0 : ℝ) + 1)) * SA z M ^ 49 := by
    have e1 : ∑ h ∈ Hset z M, wt h * N h = ∑ p ∈ Q, ∑ d ∈ D, ∑ h ∈ Hset z M, wt h * ind p d h := by
      simp only [N, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro p _
      rw [sum_comm]
    rw [e1]
    have e2 : ∀ p ∈ Q, ∑ d ∈ D, ∑ h ∈ Hset z M, wt h * ind p d h ≤
        SA z M ^ 49 * (2 / ((P0 : ℝ) + 1)) := by
      intro p hp
      obtain ⟨c, c'⟩ := p
      have hcc : c ≠ c' := by simp [Q] at hp; exact hp
      calc _ ≤ ∑ d ∈ D, SA z M ^ 49 * ((d : ℝ) ^ 2)⁻¹ := by
            apply sum_le_sum; intro d hd
            have : 0 < d := by simp only [D, mem_Ioo] at hd; omega
            exact pair_sum z M d this c c' hcc
        _ = SA z M ^ 49 * ∑ d ∈ D, ((d : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le P0 (z + 1))
            have : 0 ≤ SA z M := by
              unfold SA; apply sum_nonneg; intro a _; positivity
            positivity
    calc _ ≤ ∑ p ∈ Q, SA z M ^ 49 * (2 / ((P0 : ℝ) + 1)) := sum_le_sum e2
      _ = _ := by
        rw [sum_const]
        have : Q.card = 2352 := by simp [Q, offDiag_card]
        rw [this]; simp only [nsmul_eq_mul]; push_cast; ring
  rw [total_sum] at hsplit
  have hP : (2352 : ℝ) * (2 / ((P0 : ℝ) + 1)) ≤ 1 / 2 := by
    have : (9408 : ℝ) ≤ P0 := by exact_mod_cast hP0
    rw [show (2352 : ℝ) * (2 / ((P0 : ℝ) + 1)) = 4704 / ((P0 : ℝ) + 1) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hS : 0 ≤ SA z M ^ 49 := by
    have : 0 ≤ SA z M := by unfold SA; apply sum_nonneg; intro a _; positivity
    positivity
  nlinarith

lemma SA_lower (z M : ℕ) (hM : 0 < M) :
    Real.log (((z / M : ℕ) : ℝ) + 1) / M ≤ SA z M := by
  set J := z / M
  have hJ : J * M ≤ z := Nat.div_mul_le_self z M
  have hsub : (range J).image (fun j => j * M + 1) ⊆ Aset z M := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
    rw [mem_range] at hj
    simp only [Aset, mem_filter, mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : (j + 1) * M ≤ J * M := Nat.mul_le_mul_right M hj
      nlinarith
    · rw [show j * M + 1 = M * j + 1 by ring]
      exact (Nat.coprime_mul_left_add_left 1 M j).2 (Nat.coprime_one_left M)
  have hinj : Set.InjOn (fun j => j * M + 1) (range J) := by
    intro j _ j' _ heq
    simp only at heq
    exact Nat.eq_of_mul_eq_mul_right hM (by omega)
  have e1 : ∑ j ∈ range J, (((j * M + 1 : ℕ) : ℝ))⁻¹ ≤ SA z M := by
    rw [← sum_image (s := range J) (g := fun j : ℕ => j * M + 1) (f := fun b : ℕ => ((b : ℝ))⁻¹) hinj]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro b _ _; positivity
  have e2 : ∑ j ∈ range J, ((M : ℝ))⁻¹ * (((j + 1 : ℕ) : ℝ))⁻¹ ≤
      ∑ j ∈ range J, (((j * M + 1 : ℕ) : ℝ))⁻¹ := by
    apply sum_le_sum; intro j _
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    have : j * M + 1 ≤ M * (j + 1) := by nlinarith
    exact_mod_cast this
  rw [← mul_sum, harm_cast] at e2
  have e3 := log_add_one_le_harmonic J
  push_cast at e3
  calc Real.log ((J : ℝ) + 1) / M = ((M : ℝ))⁻¹ * Real.log ((J : ℝ) + 1) := by ring
    _ ≤ ((M : ℝ))⁻¹ * (harmonic J : ℝ) := by gcongr
    _ ≤ _ := le_trans e2 e1

lemma card_chars (r : ℕ) [NeZero r] : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r

lemma upper (f : ℕ → ℂ) (h1 : f 1 = 1) (hm : ∀ m n : ℕ, f (m * n) = f m * f n)
    (hn : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) (r : ℕ) [NeZero r] (hr : r.Prime) (y : ℕ) (hy : 1 ≤ y)
    (hyr : y ^ 7 < r) (B : ℝ)
    (htw : ∀ ψ : DirichletCharacter ℂ r, ∀ Y, 1 ≤ Y → Y ≤ y →
      ‖∑ n ∈ Icc 1 Y, f n * ψ (n : ZMod r)‖ ≤ B * Real.sqrt Y) :
    Esum y ≤ (B * (2 + Real.log y)) ^ 14 := by
  have hmom := moment f h1 hm hn r hr y hyr
  have hT : ∀ ψ : DirichletCharacter ℂ r,
      ‖∑ n ∈ Icc 1 y, f n * ψ (n : ZMod r) * ((cw n : ℝ) : ℂ)‖ ≤ B * (2 + Real.log y) :=
    fun ψ => abel_bound (fun n => f n * ψ (n : ZMod r)) B y hy (htw ψ)
  have hsum : ∑ ψ : DirichletCharacter ℂ r,
      ‖∑ n ∈ Icc 1 y, f n * ψ (n : ZMod r) * ((cw n : ℝ) : ℂ)‖ ^ 14 ≤
      (r.totient : ℝ) * (B * (2 + Real.log y)) ^ 14 := by
    calc _ ≤ ∑ ψ : DirichletCharacter ℂ r, (B * (2 + Real.log y)) ^ 14 := by
          apply sum_le_sum; intro ψ _
          exact pow_le_pow_left₀ (norm_nonneg _) (hT ψ) 14
      _ = _ := by rw [sum_const, card_univ, card_chars, nsmul_eq_mul]
  rw [hmom] at hsum
  have hpos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.2 hr.pos
  exact le_of_mul_le_mul_left hsum hpos

lemma lower (z P0 : ℕ) (hP0 : 9408 ≤ P0) :
    (Real.log (((z / P0.factorial : ℕ) : ℝ) + 1) / P0.factorial) ^ 49 / 2 ≤ Esum (z ^ 7) := by
  have hM : ∀ d, 0 < d → d ≤ P0 → d ∣ P0.factorial := fun d hd hdP => Nat.dvd_factorial hd hdP
  have h1 := SA_lower z P0.factorial (Nat.factorial_pos P0)
  have h0 : 0 ≤ Real.log (((z / P0.factorial : ℕ) : ℝ) + 1) / P0.factorial := by
    apply div_nonneg _ (by positivity)
    apply Real.log_nonneg; linarith [(Nat.cast_nonneg (z / P0.factorial) : (0:ℝ) ≤ _)]
  have h2 := good_lower z P0.factorial P0 hM hP0
  have h3 := E_lower z P0.factorial
  have h4 := pow_le_pow_left₀ h0 h1 49
  linarith

lemma final_arith (C : ℝ) (hC : 0 < C) (M : ℝ) (hM : 1 ≤ M) (l lx ly lJ : ℝ)
    (hl : 1 + 2 * Real.log M + 2 * (2 * M) ^ 49 * C ^ 14 * 17 ^ 42 ≤ l)
    (hlx : 0 ≤ lx) (hlx' : lx ≤ 3 + 14 * l) (hly : ly = 7 * l) (hlJ : l - Real.log M ≤ lJ)
    (hE : (lJ / M) ^ 49 / 2 ≤ (C * lx ^ 2 * (2 + ly)) ^ 14) : False := by
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hK : 0 ≤ 2 * (2 * M) ^ 49 * C ^ 14 * 17 ^ 42 := by positivity
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hM0 : 0 < M := by linarith
  have hA : (l / (2 * M)) ^ 49 / 2 ≤ (lJ / M) ^ 49 / 2 := by
    have h1 : l / (2 * M) ≤ lJ / M := by
      rw [div_le_div_iff₀ (by positivity) hM0]
      nlinarith
    have h2 : 0 ≤ l / (2 * M) := by positivity
    have := pow_le_pow_left₀ h2 h1 49
    linarith
  have hB : C * lx ^ 2 * (2 + ly) ≤ C * 17 ^ 3 * l ^ 3 := by
    have h1 : lx ^ 2 ≤ (17 * l) ^ 2 := pow_le_pow_left₀ hlx (by linarith) 2
    have h2 : 2 + ly ≤ 17 * l := by rw [hly]; linarith
    have h3 : 0 ≤ 2 + ly := by rw [hly]; linarith
    calc C * lx ^ 2 * (2 + ly) ≤ C * (17 * l) ^ 2 * (17 * l) := by
          apply mul_le_mul _ h2 h3 (by positivity)
          exact mul_le_mul_of_nonneg_left h1 hC.le
      _ = C * 17 ^ 3 * l ^ 3 := by ring
  have hB' : (C * lx ^ 2 * (2 + ly)) ^ 14 ≤ (C * 17 ^ 3 * l ^ 3) ^ 14 := by
    apply pow_le_pow_left₀ _ hB 14
    have h3 : 0 ≤ 2 + ly := by rw [hly]; linarith
    positivity
  have hchain := le_trans hA (le_trans hE hB')
  have e1 : (l / (2 * M)) ^ 49 / 2 = l ^ 7 * l ^ 42 / (2 * (2 * M) ^ 49) := by
    rw [div_pow]; ring
  rw [e1, div_le_iff₀ (by positivity)] at hchain
  have key : l ^ 7 * l ^ 42 ≤ (2 * (2 * M) ^ 49 * C ^ 14 * 17 ^ 42) * l ^ 42 := by
    calc _ ≤ _ := hchain
      _ = _ := by ring
  have h7 : l ^ 7 ≤ 2 * (2 * M) ^ 49 * C ^ 14 * 17 ^ 42 := le_of_mul_le_mul_right key (by positivity)
  have h8 : l ≤ l ^ 7 := le_self_pow₀ hl1 (by norm_num)
  linarith

end TypeaA

theorem Conjectures.Cuts.Refutebc9afd62e46c590e16a94f1b : ¬ (by
  classical
  exact (∀ (q : ℕ) [NeZero q] (f : ZMod q → ℂ), let U2_4 : ℝ := ((q : ℝ) ^ 3)⁻¹ * (Finset.sum Finset.univ (fun x : ZMod q => Finset.sum Finset.univ (fun h₁ : ZMod q => Finset.sum Finset.univ (fun h₂ : ZMod q => f x * star (f (x + h₁)) * star (f (x + h₂)) * f (x + h₁ + h₂))))).re; let U3_8 : ℝ := ((q : ℝ) ^ 4)⁻¹ * (Finset.sum Finset.univ (fun x : ZMod q => Finset.sum Finset.univ (fun h₁ : ZMod q => Finset.sum Finset.univ (fun h₂ : ZMod q => Finset.sum Finset.univ (fun h₃ : ZMod q => f x * star (f (x + h₁)) * star (f (x + h₂)) * star (f (x + h₃)) * f (x + h₁ + h₂) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * star (f (x + h₁ + h₂ + h₃))))))).re; U2_4 = ((q : ℝ) ^ 4)⁻¹ * Finset.sum Finset.univ (fun r : ZMod q => ‖Finset.sum Finset.univ (fun x : ZMod q => f x * Complex.exp ((((2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ^ 4) ∧ 0 ≤ U2_4 ∧ 0 ≤ U3_8 ∧ U2_4 ^ 2 ≤ U3_8) ∧ (∀ (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (b c : ZMod q), 2 < q → b ≠ 0 → ‖Finset.sum Finset.univ (fun x : ZMod q => Complex.exp ((((2 * Real.pi * (((b * x ^ 2 + c * x).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))‖ = Real.sqrt (q : ℝ)) ∧ ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ A : ℝ, 1 ≤ A → ∃ (C_A : ℝ) (x₀ : ℕ), 0 < C_A ∧ 100 ≤ x₀ ∧ ∀ (x q : ℕ) (a : ℤ), x₀ ≤ x → Nat.Prime q → 2 < q → (1 : ℝ) / 2 * Real.sqrt (x : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 2 * Real.sqrt (x : ℝ) → Int.gcd a q = 1 → ∃ f : ℕ → ℂ, f 1 = 1 ∧ (∀ m n : ℕ, f (m * n) = f m * f n) ∧ (∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) ∧ (∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) (Y : ℕ) (t : ℝ), (r : ℝ) ≤ (x : ℝ) ^ A → 1 ≤ Y → Y ≤ x → |t| ≤ (x : ℝ) ^ A → ‖Finset.sum (Finset.Icc 1 Y) (fun n => f n * ψ (n : ZMod r) * ((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤ C_A * Real.sqrt (Y : ℝ) * (Real.log (x : ℝ)) ^ 2) ∧ (1 : ℝ) / 5 * (x : ℝ) ^ ((3 : ℝ) / 4) ≤ ‖Finset.sum (Finset.Icc 1 x) (fun n => f n * Complex.exp ((((2 * Real.pi * ((a : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))‖) ∧ (∃ (C : ℝ) (q₀ : ℕ), 0 < C ∧ 5 ≤ q₀ ∧ ∀ (q : ℕ) [NeZero q] [Fact (Nat.Prime q)] (a : ZMod q), q₀ ≤ q → a ≠ 0 → ∃ S : Finset (ZMod q), (0 : ZMod q) ∉ S ∧ (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖Finset.sum S (fun r => χ r)‖ ≤ C * Real.sqrt ((q : ℝ) * Real.log (q : ℝ))) ∧ (∀ b c : ZMod q, (b ≠ 0 ∨ c ≠ 0) → ‖Finset.sum S (fun r => Complex.exp ((((2 * Real.pi * (((b * r ^ 2 + c * r).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ≤ C * Real.sqrt ((q : ℝ) * Real.log (q : ℝ))) ∧ (1 : ℝ) / 10 * (q : ℝ) ^ ((3 : ℝ) / 2) ≤ ‖Finset.sum S (fun r => Finset.sum S (fun s => Complex.exp ((((2 * Real.pi * (((a * r * s).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))‖)) := by
  intro hall
  obtain ⟨-, -, h3, -⟩ := hall
  obtain ⟨C, x₀, hC, -, H⟩ :=
    h3 (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz) 8 (by norm_num)
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℕ, 9408 ≤ P0 := ⟨10000, by norm_num⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = P0.factorial := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hMdef]; exact Nat.factorial_pos P0
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = 1 + 2 * Real.log M + 2 * (2 * (M : ℝ)) ^ 49 * C ^ 14 * 17 ^ 42 :=
    ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ, z = ⌈Real.exp L0⌉₊ + x₀ + 2 := ⟨_, rfl⟩
  have hzL : L0 ≤ Real.log z := by
    have h1 : Real.exp L0 ≤ z := by
      have := Nat.le_ceil (Real.exp L0)
      have h2 : ((⌈Real.exp L0⌉₊ : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp L0⌉₊ ≤ z)
      linarith
    calc L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log z := Real.log_le_log (Real.exp_pos _) h1
  have hz2 : 2 ≤ z := by omega
  have hzx : x₀ < z := by omega
  obtain ⟨y, hydef⟩ : ∃ y : ℕ, y = z ^ 7 := ⟨_, rfl⟩
  have hzy : z ≤ y := by rw [hydef]; exact Nat.le_self_pow (by norm_num) z
  obtain ⟨p, hp, hyp, hp2y⟩ := Nat.exists_prime_lt_and_le_two_mul y (by omega)
  obtain ⟨r, hr, hyr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (y ^ 7) (pow_ne_zero 7 (by omega))
  have hp3 : 2 < p := by omega
  have hx0 : x₀ ≤ p ^ 2 := by
    have : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
    omega
  have hsq : Real.sqrt (((p ^ 2 : ℕ) : ℝ)) = p := by
    push_cast; exact Real.sqrt_sq (by positivity)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨f, hf1, hfm, hfn, htw, -⟩ := H (p ^ 2) p 1 hx0 hp hp3 (by rw [hsq]; linarith)
    (by rw [hsq]; linarith) (by simp)
  have : NeZero r := ⟨hr.ne_zero⟩
  have hr8 : (r : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) ^ (8 : ℝ) := by
    have hle : r ≤ (p ^ 2) ^ 8 := by
      calc r ≤ 2 * y ^ 7 := hr2
        _ ≤ 2 * p ^ 7 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hyp.le 7)
        _ ≤ p * p ^ 7 := Nat.mul_le_mul_right _ (by omega)
        _ = p ^ 8 := by ring
        _ ≤ p ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = (p ^ 2) ^ 8 := by ring
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hle
  have htw' : ∀ ψ : DirichletCharacter ℂ r, ∀ Y, 1 ≤ Y → Y ≤ y →
      ‖∑ n ∈ Finset.Icc 1 Y, f n * ψ (n : ZMod r)‖ ≤
        (C * Real.log ((p ^ 2 : ℕ) : ℝ) ^ 2) * Real.sqrt Y := by
    intro ψ Y hY1 hYy
    have hYx : Y ≤ p ^ 2 := by
      have : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
      omega
    have := htw r ψ Y 0 hr8 hY1 hYx (by rw [abs_zero]; positivity)
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hU := TypeaA.upper f hf1 hfm hfn r hr y (by omega) hyr _ htw'
  have hL := TypeaA.lower z P0 hP0
  rw [← hMdef, ← hydef] at hL
  have hp21 : 1 ≤ p ^ 2 := pow_pos hp.pos 2
  have hlx : 0 ≤ Real.log ((p ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hp21)
  have hzR : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hlx' : Real.log ((p ^ 2 : ℕ) : ℝ) ≤ 3 + 14 * Real.log z := by
    have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ 4 * (z : ℝ) ^ 14 := by
      have : p ^ 2 ≤ 4 * z ^ 14 := by
        calc p ^ 2 ≤ (2 * y) ^ 2 := Nat.pow_le_pow_left hp2y 2
          _ = 4 * z ^ 14 := by rw [hydef]; ring
      exact_mod_cast this
    have h2 : Real.log ((p ^ 2 : ℕ) : ℝ) ≤ Real.log (4 * (z : ℝ) ^ 14) :=
      Real.log_le_log (by exact_mod_cast hp21) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h2
    have h3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hly : Real.log (y : ℝ) = 7 * Real.log z := by
    rw [hydef]; push_cast; rw [Real.log_pow]; norm_num
  have hlJ : Real.log z - Real.log M ≤ Real.log (((z / M : ℕ) : ℝ) + 1) := by
    have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
    have h1 : (z : ℝ) / M ≤ ((z / M : ℕ) : ℝ) + 1 := by
      have := Nat.lt_div_mul_add (a := z) hMpos
      have h2 : (z : ℝ) ≤ ((z / M : ℕ) : ℝ) * M + M := by exact_mod_cast this.le
      rw [div_le_iff₀ hMR]; linarith
    rw [← Real.log_div hzR.ne' hMR.ne']
    exact Real.log_le_log (by positivity) h1
  exact TypeaA.final_arith C hC M hM1 (Real.log z) (Real.log ((p ^ 2 : ℕ) : ℝ)) (Real.log y)
    (Real.log (((z / M : ℕ) : ℝ) + 1)) (by rw [← hL0]; exact hzL) hlx hlx' hly hlJ (le_trans hL hU)
