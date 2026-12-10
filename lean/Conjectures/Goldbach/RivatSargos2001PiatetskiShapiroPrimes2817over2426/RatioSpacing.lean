import Conjectures.Cuts.Task31e1f893f221331ee19710f3

namespace RivatSargos2001
noncomputable section
open Finset Real PSScratch.HBSpacing

/-- A generalization of PSScratch.HBSpacing.hb_spacing_lemma from the
    verified Fourier module. Both coordinates of the first fraction may
    vary independently from 1 to 2H. The second fraction is transformed
    by any function with the indicated lower bound on its differences. -/
theorem transformed_fraction_spacing (φ : ℝ → ℝ) {g V : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hV : 0 ≤ V)
    (hφ : ∀ {x y : ℝ}, 1/2 ≤ x → x ≤ 2 → 1/2 ≤ y → y ≤ 2 → (g/2)*|x-y| ≤ |φ x-φ y|)
    (H N : ℕ) (hH : 1 ≤ H) (hN : 1 ≤ N) :
    ((((Finset.Icc 1 (2 * H) ×ˢ Finset.Icc 1 (2 * H)) ×ˢ
       (Finset.Icc N (2 * N) ×ˢ Finset.Icc N (2 * N))).filter
      (fun x => |(x.1.1 : ℝ) / (x.1.2 : ℝ) - φ ((x.2.1 : ℝ) / (x.2.2 : ℝ))| ≤ V)).card : ℝ) ≤
      (256 / g) * V * (H : ℝ) ^ 2 * (N : ℝ) ^ 2 +
      16 * (H : ℝ) * (N : ℝ) * (2 + Real.log (2 * (H : ℝ)) + Real.log (2 * (N : ℝ))) := by
  let S := ((Finset.Icc 1 (2 * H) ×ˢ Finset.Icc 1 (2 * H)) ×ˢ
       (Finset.Icc N (2 * N) ×ˢ Finset.Icc N (2 * N))).filter
      (fun x => |(x.1.1 : ℝ) / (x.1.2 : ℝ) - φ ((x.2.1 : ℝ) / (x.2.2 : ℝ))| ≤ V)
  have hpart : S.card = ∑ de ∈ Finset.Icc 1 (2 * H) ×ˢ Finset.Icc 1 (2 * N),
      (S.filter fun x => (Nat.gcd x.1.1 x.1.2, Nat.gcd x.2.1 x.2.2) = de).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro hx
        have hmem := (Finset.mem_filter.mp hx).1
        simp only [Finset.mem_product, Finset.mem_Icc] at hmem
        refine ⟨(Nat.gcd x.1.1 x.1.2, Nat.gcd x.2.1 x.2.2), ?_, hx, rfl⟩
        have h1 : 1 ≤ Nat.gcd x.1.1 x.1.2 := Nat.gcd_pos_of_pos_left _ (by omega)
        have h2 : Nat.gcd x.1.1 x.1.2 ≤ 2 * H := (Nat.gcd_le_left _ (by omega)).trans hmem.1.1.2
        have h3 : 1 ≤ Nat.gcd x.2.1 x.2.2 := Nat.gcd_pos_of_pos_left _ (by omega)
        have h4 : Nat.gcd x.2.1 x.2.2 ≤ 2 * N := (Nat.gcd_le_left _ (by omega)).trans hmem.2.1.2
        exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    · intro p _ q _ hpq
      refine Finset.disjoint_left.mpr fun x hxp hxq => hpq ?_
      exact ((Finset.mem_filter.mp hxp).2.symm.trans (Finset.mem_filter.mp hxq).2)
  have hfiber : ∀ d ∈ Finset.Icc 1 (2 * H), ∀ e ∈ Finset.Icc 1 (2 * N),
      ((S.filter fun x => (Nat.gcd x.1.1 x.1.2, Nat.gcd x.2.1 x.2.2) = (d, e)).card : ℝ) ≤
      (4 / g) * V * (((2 * H : ℝ) / (d : ℝ)) ^ 2) * (((2 * N : ℝ) / (e : ℝ)) ^ 2) +
      min (((2 * H : ℝ) / (d : ℝ)) ^ 2) (((2 * N : ℝ) / (e : ℝ)) ^ 2) := by
    intro d hd e he
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    let A := 2 * H / d
    let R := 2 * N / e
    let F := S.filter fun x => (Nat.gcd x.1.1 x.1.2, Nat.gcd x.2.1 x.2.2) = (d, e)
    let T := F.image (fun x => ((x.1.1 / d, x.1.2 / d), (x.2.1 / e, x.2.2 / e)))
    have hF_eq : F.card = T.card := by
      symm
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hxde := (Finset.mem_filter.mp hx).2
      have hyde := (Finset.mem_filter.mp hy).2
      have hdx : d = Nat.gcd x.1.1 x.1.2 := (Prod.mk.inj hxde).1.symm
      have hex : e = Nat.gcd x.2.1 x.2.2 := (Prod.mk.inj hxde).2.symm
      have hdy : d = Nat.gcd y.1.1 y.1.2 := (Prod.mk.inj hyde).1.symm
      have hey : e = Nat.gcd y.2.1 y.2.2 := (Prod.mk.inj hyde).2.symm
      have h11 : x.1.1 / d = y.1.1 / d := by simpa using congrArg (fun p => p.1.1) hxy
      have h12 : x.1.2 / d = y.1.2 / d := by simpa using congrArg (fun p => p.1.2) hxy
      have h21 : x.2.1 / e = y.2.1 / e := by simpa using congrArg (fun p => p.2.1) hxy
      have h22 : x.2.2 / e = y.2.2 / e := by simpa using congrArg (fun p => p.2.2) hxy
      have e11 : x.1.1 = y.1.1 := by
        have hx1 := Nat.div_mul_cancel (hdx ▸ Nat.gcd_dvd_left x.1.1 x.1.2)
        have hy1 := Nat.div_mul_cancel (hdy ▸ Nat.gcd_dvd_left y.1.1 y.1.2)
        rw [← hx1, h11, hy1]
      have e12 : x.1.2 = y.1.2 := by
        have hx2 := Nat.div_mul_cancel (hdx ▸ Nat.gcd_dvd_right x.1.1 x.1.2)
        have hy2 := Nat.div_mul_cancel (hdy ▸ Nat.gcd_dvd_right y.1.1 y.1.2)
        rw [← hx2, h12, hy2]
      have e21 : x.2.1 = y.2.1 := by
        have hx3 := Nat.div_mul_cancel (hex ▸ Nat.gcd_dvd_left x.2.1 x.2.2)
        have hy3 := Nat.div_mul_cancel (hey ▸ Nat.gcd_dvd_left y.2.1 y.2.2)
        rw [← hx3, h21, hy3]
      have e22 : x.2.2 = y.2.2 := by
        have hx4 := Nat.div_mul_cancel (hex ▸ Nat.gcd_dvd_right x.2.1 x.2.2)
        have hy4 := Nat.div_mul_cancel (hey ▸ Nat.gcd_dvd_right y.2.1 y.2.2)
        rw [← hx4, h22, hy4]
      ext <;> assumption
    have hT_props : ∀ z ∈ T,
        z.1 ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A ∧
        z.2 ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 R ∧
        Nat.Coprime z.1.1 z.1.2 ∧ Nat.Coprime z.2.1 z.2.2 ∧
        (1 / 2 : ℝ) ≤ (z.2.1 : ℝ) / (z.2.2 : ℝ) ∧ (z.2.1 : ℝ) / (z.2.2 : ℝ) ≤ 2 ∧
        |(z.1.1 : ℝ) / (z.1.2 : ℝ) - φ ((z.2.1 : ℝ) / (z.2.2 : ℝ))| ≤ V := by
      intro z hz
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hxS, hxde⟩ := Finset.mem_filter.mp hxF
      obtain ⟨hxbox, hxV⟩ := Finset.mem_filter.mp hxS
      simp only [Finset.mem_product, Finset.mem_Icc] at hxbox
      have hdx : d = Nat.gcd x.1.1 x.1.2 := (Prod.mk.inj hxde).1.symm
      have hex : e = Nat.gcd x.2.1 x.2.2 := (Prod.mk.inj hxde).2.symm
      have hd11 : d ∣ x.1.1 := hdx ▸ Nat.gcd_dvd_left _ _
      have hd12 : d ∣ x.1.2 := hdx ▸ Nat.gcd_dvd_right _ _
      have he21 : e ∣ x.2.1 := hex ▸ Nat.gcd_dvd_left _ _
      have he22 : e ∣ x.2.2 := hex ▸ Nat.gcd_dvd_right _ _
      have hpos11 : 1 ≤ x.1.1 / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd11) (by omega)
      have hpos12 : 1 ≤ x.1.2 / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd12) (by omega)
      have hpos21 : 1 ≤ x.2.1 / e := Nat.div_pos (Nat.le_of_dvd (by omega) he21) (by omega)
      have hpos22 : 1 ≤ x.2.2 / e := Nat.div_pos (Nat.le_of_dvd (by omega) he22) (by omega)
      have hcop1 : Nat.Coprime (x.1.1 / d) (x.1.2 / d) :=
        hdx ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
      have hcop2 : Nat.Coprime (x.2.1 / e) (x.2.2 / e) :=
        hex ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
      have hq1 : ((x.1.1 / d : ℕ) : ℝ) / ((x.1.2 / d : ℕ) : ℝ) = (x.1.1 : ℝ) / (x.1.2 : ℝ) := by
        have h1 : ((x.1.1 / d : ℕ) : ℝ) * (d : ℝ) = (x.1.1 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd11
        have h2 : ((x.1.2 / d : ℕ) : ℝ) * (d : ℝ) = (x.1.2 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd12
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        rw [← h1, ← h2, mul_div_mul_right _ _ hd0]
      have hq2 : ((x.2.1 / e : ℕ) : ℝ) / ((x.2.2 / e : ℕ) : ℝ) = (x.2.1 : ℝ) / (x.2.2 : ℝ) := by
        have h1 : ((x.2.1 / e : ℕ) : ℝ) * (e : ℝ) = (x.2.1 : ℝ) := by exact_mod_cast Nat.div_mul_cancel he21
        have h2 : ((x.2.2 / e : ℕ) : ℝ) * (e : ℝ) = (x.2.2 : ℝ) := by exact_mod_cast Nat.div_mul_cancel he22
        have he0 : (e : ℝ) ≠ 0 := by positivity
        rw [← h1, ← h2, mul_div_mul_right _ _ he0]
      have hhalf : (1 / 2 : ℝ) ≤ (x.2.1 : ℝ) / (x.2.2 : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < x.2.2 by omega))]
        have : (x.2.2 : ℝ) ≤ 2 * (x.2.1 : ℝ) := by exact_mod_cast (show x.2.2 ≤ 2 * x.2.1 by omega)
        linarith
      have htwo : (x.2.1 : ℝ) / (x.2.2 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < x.2.2 by omega))]
        have : (x.2.1 : ℝ) ≤ 2 * (x.2.2 : ℝ) := by exact_mod_cast (show x.2.1 ≤ 2 * x.2.2 by omega)
        linarith
      refine ⟨?_, ?_, hcop1, hcop2, hq2 ▸ hhalf, hq2 ▸ htwo, hq1 ▸ hq2 ▸ hxV⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpos11, Nat.div_le_div_right hxbox.1.1.2⟩,
          Finset.mem_Icc.mpr ⟨hpos12, Nat.div_le_div_right hxbox.1.2.2⟩⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpos21, Nat.div_le_div_right hxbox.2.1.2⟩,
          Finset.mem_Icc.mpr ⟨hpos22, Nat.div_le_div_right hxbox.2.2.2⟩⟩
    have hB1 : (T.card : ℝ) ≤ (R : ℝ) ^ 2 * (1 + 2 * V * (A : ℝ) ^ 2) := by
      by_cases hT0 : T = ∅
      · simp [hT0]; positivity
      · have hA1 : 1 ≤ A := by
          obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
          have hp := (hT_props z hz).1
          simp only [Finset.mem_product, Finset.mem_Icc] at hp
          omega
        have hpart2 : T.card = ∑ rs ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 R,
            (T.filter fun z => z.2 = rs).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext z; simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hz; exact ⟨z.2, (hT_props z hz).2.1, hz, rfl⟩
            · rintro ⟨_, _, hz, _⟩; exact hz
          · intro p _ q _ hpq
            refine Finset.disjoint_left.mpr fun z hzp hzq => hpq ?_
            exact (Finset.mem_filter.mp hzp).2.symm.trans (Finset.mem_filter.mp hzq).2
        rw [hpart2, Nat.cast_sum]
        have hper : ∀ rs ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 R,
            ((T.filter fun z => z.2 = rs).card : ℝ) ≤ 1 + 2 * V * (A : ℝ) ^ 2 := by
          intro rs _
          let Fib := T.filter fun z => z.2 = rs
          have hsep := card_le_of_separated Fib (fun z => (z.1.1 : ℝ) / (z.1.2 : ℝ))
            (y := φ ((rs.1 : ℝ) / (rs.2 : ℝ))) (V := V) (d := 1 / ((A : ℝ) ^ 2)) hV
            (by positivity)
            (fun z hz => by
              obtain ⟨hzT, hzeq⟩ := Finset.mem_filter.mp hz
              simpa [hzeq] using (hT_props z hzT).2.2.2.2.2.2)
            (fun z1 hz1 z2 hz2 hne => by
              obtain ⟨hz1T, hz1eq⟩ := Finset.mem_filter.mp hz1
              obtain ⟨hz2T, hz2eq⟩ := Finset.mem_filter.mp hz2
              have hne1 : z1.1 ≠ z2.1 := fun h => hne (Prod.ext h (hz1eq.trans hz2eq.symm))
              have hp1 := hT_props z1 hz1T
              have hp2 := hT_props z2 hz2T
              simp only [Finset.mem_product, Finset.mem_Icc] at hp1 hp2
              exact coprime_frac_sep hp1.2.2.1 hp2.2.2.1 (by omega) (by omega) hp1.1.2.2 hp2.1.2.2 hne1)
          have hdiv : 2 * V / (1 / ((A : ℝ) ^ 2)) = 2 * V * (A : ℝ) ^ 2 := by field_simp
          linarith
        calc
          _ ≤ ∑ _rs ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 R, (1 + 2 * V * (A : ℝ) ^ 2) :=
            Finset.sum_le_sum hper
          _ = (R : ℝ) ^ 2 * (1 + 2 * V * (A : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.card_Icc]
            push_cast
            ring
    have hB2 : (T.card : ℝ) ≤ (A : ℝ) ^ 2 * (1 + (4 / g) * V * (R : ℝ) ^ 2) := by
      by_cases hT0 : T = ∅
      · simp [hT0]; positivity
      · have hR1 : 1 ≤ R := by
          obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
          have hp := (hT_props z hz).2.1
          simp only [Finset.mem_product, Finset.mem_Icc] at hp
          omega
        have hpart1 : T.card = ∑ aq ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
            (T.filter fun z => z.1 = aq).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext z; simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hz; exact ⟨z.1, (hT_props z hz).1, hz, rfl⟩
            · rintro ⟨_, _, hz, _⟩; exact hz
          · intro p _ q _ hpq
            refine Finset.disjoint_left.mpr fun z hzp hzq => hpq ?_
            exact (Finset.mem_filter.mp hzp).2.symm.trans (Finset.mem_filter.mp hzq).2
        rw [hpart1, Nat.cast_sum]
        have hper : ∀ aq ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
            ((T.filter fun z => z.1 = aq).card : ℝ) ≤ 1 + (4 / g) * V * (R : ℝ) ^ 2 := by
          intro aq _
          let Fib := T.filter fun z => z.1 = aq
          have hsep := card_le_of_separated Fib (fun z => φ ((z.2.1 : ℝ) / (z.2.2 : ℝ)))
            (y := (aq.1 : ℝ) / (aq.2 : ℝ)) (V := V) (d := (g / 2) / ((R : ℝ) ^ 2)) hV
            (by positivity)
            (fun z hz => by
              obtain ⟨hzT, hzeq⟩ := Finset.mem_filter.mp hz
              rw [abs_sub_comm]
              simpa [hzeq] using (hT_props z hzT).2.2.2.2.2.2)
            (fun z1 hz1 z2 hz2 hne => by
              obtain ⟨hz1T, hz1eq⟩ := Finset.mem_filter.mp hz1
              obtain ⟨hz2T, hz2eq⟩ := Finset.mem_filter.mp hz2
              have hne2 : z1.2 ≠ z2.2 := fun h => hne (Prod.ext (hz1eq.trans hz2eq.symm) h)
              have hp1 := hT_props z1 hz1T
              have hp2 := hT_props z2 hz2T
              simp only [Finset.mem_product, Finset.mem_Icc] at hp1 hp2
              have hfr := coprime_frac_sep hp1.2.2.2.1 hp2.2.2.2.1 (by omega) (by omega)
                hp1.2.1.2.2 hp2.2.1.2.2 hne2
              have hmvt := hφ hp1.2.2.2.2.1 hp1.2.2.2.2.2.1
                hp2.2.2.2.2.1 hp2.2.2.2.2.2.1
              calc
                (g / 2) / ((R : ℝ) ^ 2) = (g / 2) * (1 / ((R : ℝ) ^ 2)) := by ring
                _ ≤ (g / 2) * |(z1.2.1 : ℝ) / (z1.2.2 : ℝ) - (z2.2.1 : ℝ) / (z2.2.2 : ℝ)| :=
                  mul_le_mul_of_nonneg_left hfr (by positivity)
                _ ≤ _ := hmvt)
          have hdiv : 2 * V / ((g / 2) / ((R : ℝ) ^ 2)) = (4 / g) * V * (R : ℝ) ^ 2 := by
            field_simp [hg0.ne']
            ring
          linarith
        calc
          _ ≤ ∑ _aq ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A, (1 + (4 / g) * V * (R : ℝ) ^ 2) :=
            Finset.sum_le_sum hper
          _ = (A : ℝ) ^ 2 * (1 + (4 / g) * V * (R : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.card_Icc]
            push_cast
            ring
    have hAle : (A : ℝ) ≤ (2 * H : ℝ) / (d : ℝ) := by
      have : (A : ℝ) * (d : ℝ) ≤ (2 * H : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2 * H) d
      exact (le_div_iff₀ (by positivity)).mpr this
    have hRle : (R : ℝ) ≤ (2 * N : ℝ) / (e : ℝ) := by
      have : (R : ℝ) * (e : ℝ) ≤ (2 * N : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2 * N) e
      exact (le_div_iff₀ (by positivity)).mpr this
    have hA2 : (A : ℝ) ^ 2 ≤ ((2 * H : ℝ) / (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hAle 2
    have hR2 : (R : ℝ) ^ 2 ≤ ((2 * N : ℝ) / (e : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hRle 2
    have h2le4g : (2 : ℝ) ≤ 4 / g := by
      rw [le_div_iff₀ hg0]; linarith
    have hB1' : (T.card : ℝ) ≤
        (4 / g) * V * (((2 * H : ℝ) / (d : ℝ)) ^ 2) * (((2 * N : ℝ) / (e : ℝ)) ^ 2) +
        ((2 * N : ℝ) / (e : ℝ)) ^ 2 := by
      have hmul : (R : ℝ) ^ 2 * (2 * V * (A : ℝ) ^ 2) ≤
          (4 / g) * V * (((2 * H : ℝ) / (d : ℝ)) ^ 2) * (((2 * N : ℝ) / (e : ℝ)) ^ 2) := by
        calc
          _ = 2 * V * (A : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
          _ ≤ (4 / g) * V * (A : ℝ) ^ 2 * (R : ℝ) ^ 2 := by gcongr
          _ ≤ _ := by gcongr
      nlinarith
    have hB2' : (T.card : ℝ) ≤
        (4 / g) * V * (((2 * H : ℝ) / (d : ℝ)) ^ 2) * (((2 * N : ℝ) / (e : ℝ)) ^ 2) +
        ((2 * H : ℝ) / (d : ℝ)) ^ 2 := by
      have hmul : (A : ℝ) ^ 2 * ((4 / g) * V * (R : ℝ) ^ 2) ≤
          (4 / g) * V * (((2 * H : ℝ) / (d : ℝ)) ^ 2) * (((2 * N : ℝ) / (e : ℝ)) ^ 2) := by
        calc
          _ = (4 / g) * V * (A : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
          _ ≤ _ := by gcongr
      nlinarith
    rw [hF_eq]
    exact le_min hB2' hB1' |>.trans_eq (by rw [add_min])
  rw [hpart, Nat.cast_sum, Finset.sum_product]
  calc
    ∑ d ∈ Finset.Icc 1 (2 * H), ∑ e ∈ Finset.Icc 1 (2 * N),
        ((S.filter fun x => (Nat.gcd x.1.1 x.1.2, Nat.gcd x.2.1 x.2.2) = (d, e)).card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 (2 * H), ∑ e ∈ Finset.Icc 1 (2 * N),
          ((4 / g) * V * (((2 * H : ℝ) / (d : ℝ)) ^ 2) * (((2 * N : ℝ) / (e : ℝ)) ^ 2) +
           min (((2 * H : ℝ) / (d : ℝ)) ^ 2) (((2 * N : ℝ) / (e : ℝ)) ^ 2)) :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hfiber d hd e he
    _ = (∑ d ∈ Finset.Icc 1 (2 * H), ∑ e ∈ Finset.Icc 1 (2 * N),
          (4 / g) * V * (((2 * H : ℝ) / (d : ℝ)) ^ 2) * (((2 * N : ℝ) / (e : ℝ)) ^ 2)) +
        (∑ d ∈ Finset.Icc 1 (2 * H), ∑ e ∈ Finset.Icc 1 (2 * N),
          min (((2 * H : ℝ) / (d : ℝ)) ^ 2) (((2 * N : ℝ) / (e : ℝ)) ^ 2)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (256 / g) * V * (H : ℝ) ^ 2 * (N : ℝ) ^ 2 +
        16 * (H : ℝ) * (N : ℝ) * (2 + Real.log (2 * (H : ℝ)) + Real.log (2 * (N : ℝ))) := by
        refine add_le_add ?_ (sum_min_sq_le H N hH hN)
        have hfac : ∑ d ∈ Finset.Icc 1 (2 * H), ∑ e ∈ Finset.Icc 1 (2 * N),
            (4 / g) * V * (((2 * H : ℝ) / (d : ℝ)) ^ 2) * (((2 * N : ℝ) / (e : ℝ)) ^ 2) =
            ((64 / g) * V * (H : ℝ) ^ 2 * (N : ℝ) ^ 2) *
            ((∑ d ∈ Finset.Icc 1 (2 * H), (1 : ℝ) / ((d : ℝ) ^ 2)) *
             (∑ e ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / ((e : ℝ) ^ 2))) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        rw [hfac]
        have hs1 := sum_inv_sq_le_two (2 * H)
        have hs2 := sum_inv_sq_le_two (2 * N)
        have h1 : (0 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (2 * H), (1 : ℝ) / ((d : ℝ) ^ 2) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h2 : (0 : ℝ) ≤ ∑ e ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / ((e : ℝ) ^ 2) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hprod : (∑ d ∈ Finset.Icc 1 (2 * H), (1 : ℝ) / ((d : ℝ) ^ 2)) *
            (∑ e ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / ((e : ℝ) ^ 2)) ≤ 4 := by nlinarith
        have hbase : (0 : ℝ) ≤ (64 / g) * V * (H : ℝ) ^ 2 * (N : ℝ) ^ 2 := by positivity
        calc
          ((64 / g) * V * (H : ℝ) ^ 2 * (N : ℝ) ^ 2) *
              ((∑ d ∈ Finset.Icc 1 (2 * H), (1 : ℝ) / ((d : ℝ) ^ 2)) *
               (∑ e ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / ((e : ℝ) ^ 2)))
            ≤ ((64 / g) * V * (H : ℝ) ^ 2 * (N : ℝ) ^ 2) * 4 :=
              mul_le_mul_of_nonneg_left hprod hbase
          _ = _ := by ring

def inversePowerSeparation (r : ℝ) := min 1 ((-r)*(2:ℝ)^(r-1))

private theorem inversePowerSeparation_pos {r : ℝ} (hr : r < 0) : 0 < inversePowerSeparation r := by
  dsimp [inversePowerSeparation]
  exact lt_min (by norm_num) (mul_pos (neg_pos.mpr hr) (by positivity))

/-- Uniform spacing of the reciprocal power of a ratio on [1/2,2]. -/
theorem inversePower_separation {r x y : ℝ} (hr : r < 0)
    (hx₀ : 1/2 ≤ x) (hx₁ : x ≤ 2) (hy₀ : 1/2 ≤ y) (hy₁ : y ≤ 2) :
    (inversePowerSeparation r/2)*|x-y| ≤ |x^r-y^r| := by
  have step {a b : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 2) (hab : a < b) :
      (inversePowerSeparation r/2)*(b-a) ≤ a^r-b^r := by
    have hder {t : ℝ} (ht : a ≤ t) : HasDerivAt (fun z : ℝ => z^r) (r*t^(r-1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith))
    obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^r) (fun t => r*t^(r-1)) hab
      (fun t ht => (hder ht.1).continuousAt.continuousWithinAt) (fun t ht => hder ht.1.le)
    have he := (div_eq_iff (sub_pos.mpr hab).ne').mp heq.symm
    have hpow := Real.rpow_le_rpow_of_nonpos (by linarith [ht.1] : 0 < t)
      (ht.2.le.trans hb) (by linarith : r-1 ≤ 0)
    have hcoef : inversePowerSeparation r/2 ≤ (-r)*t^(r-1) := by
      have hle : inversePowerSeparation r ≤ (-r)*(2:ℝ)^(r-1) := min_le_right .. 
      have hp := inversePowerSeparation_pos hr
      exact (show inversePowerSeparation r/2 ≤ inversePowerSeparation r by linarith).trans
        (hle.trans (mul_le_mul_of_nonneg_left hpow (neg_nonneg.mpr hr.le)))
    apply (mul_le_mul_of_nonneg_right hcoef (sub_pos.mpr hab).le).trans_eq
    linarith only [he]
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
    have h' := step hx₀ hy₁ h
    linarith only [h'.trans (le_abs_self _)]
  · simp [h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le),abs_sub_comm (x^r)]
    exact (step hy₀ hx₁ h).trans (le_abs_self _)

/-- Triples with a positive integer Fourier resonance. H bounds the
    witness, while S gives the independent dyadic frequency scale. -/
def positiveResonances (S Q H : ℕ) (r Z : ℝ) : Finset (ℕ × (ℕ × ℕ)) :=
  ((Ioc S (2*S)) ×ˢ (Icc Q (2*Q) ×ˢ Icc Q (2*Q))).filter
    (fun z : ℕ × (ℕ × ℕ) => 0 < ((Icc 1 (2*H)).filter
      (fun k : ℕ => |(z.1:ℝ)*((z.2.1:ℝ)/z.2.2)^r-(k:ℝ)| ≤ Z)).card)

theorem positiveResonances_card {r Z : ℝ} {S Q H : ℕ} (hr : r < 0) (hZ : 0 ≤ Z)
    (hS : 0 < S) (hQ : 0 < Q) (hSH : S ≤ H) :
    ((positiveResonances S Q H r Z).card : ℝ) ≤
      (256/inversePowerSeparation r)*(Z/S)*(H:ℝ)^2*(Q:ℝ)^2 +
      16*(H:ℝ)*(Q:ℝ)*(2+Real.log (2*(H:ℝ))+Real.log (2*(Q:ℝ))) := by
  classical
  have hs : 0 < (S:ℝ) := by exact_mod_cast hS
  let C := (((Icc 1 (2*H) ×ˢ Icc 1 (2*H)) ×ˢ (Icc Q (2*Q) ×ˢ Icc Q (2*Q)))).filter
    (fun z => |(z.1.1:ℝ)/z.1.2-((z.2.1:ℝ)/z.2.2)^r| ≤ Z/S)
  have hnear {z : ℕ × (ℕ × ℕ)} (hz : z ∈ positiveResonances S Q H r Z) :
      ∃ k ∈ Icc 1 (2*H), |(z.1:ℝ)*((z.2.1:ℝ)/z.2.2)^r-k| ≤ Z := by
    rw [positiveResonances,mem_filter] at hz
    obtain ⟨k,hk⟩ := card_pos.mp hz.2
    exact ⟨k,mem_filter.mp hk⟩
  let k := fun z : ℕ × (ℕ × ℕ) => if hz : z ∈ positiveResonances S Q H r Z then (hnear hz).choose else 0
  have hsub : (positiveResonances S Q H r Z).card ≤ C.card := by
    apply card_le_card_of_injOn (fun z => ((k z,z.1),z.2))
    · intro z hz
      change z ∈ positiveResonances S Q H r Z at hz
      have hz' := hz
      rw [positiveResonances,mem_filter] at hz'
      have hzp := hz'.1
      obtain ⟨hss,hqq⟩ := mem_product.mp hzp
      have hspec : k z ∈ Icc 1 (2*H) ∧ |(z.1:ℝ)*((z.2.1:ℝ)/z.2.2)^r-k z| ≤ Z := by
        simpa only [k,dite_eq_left hz] using (hnear hz).choose_spec
      have hzr : 0 < (z.1:ℝ) := by exact_mod_cast hS.trans (mem_Ioc.mp hss).1
      have hSr : (S:ℝ) ≤ z.1 := by exact_mod_cast (mem_Ioc.mp hss).1.le
      have hzlo := (mem_Ioc.mp hss).1
      have hzhi := (mem_Ioc.mp hss).2
      have hwit : z.1 ∈ Icc 1 (2*H) := mem_Icc.mpr ⟨by omega,by omega⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hspec.1,hwit⟩,hqq⟩,?_⟩
      apply le_trans _ (div_le_div_of_nonneg_left hZ hs hSr)
      rw [le_div_iff₀ hzr]
      have he : (((k z:ℕ):ℝ)/z.1-((z.2.1:ℝ)/z.2.2)^r)*(z.1:ℝ) =
          -((z.1:ℝ)*((z.2.1:ℝ)/z.2.2)^r-k z) := by field_simp [hzr.ne']; ring
      calc
        _ = |(((k z:ℕ):ℝ)/z.1-((z.2.1:ℝ)/z.2.2)^r)*(z.1:ℝ)| := by rw [abs_mul,abs_of_pos hzr]
        _ ≤ _ := by rw [he,abs_neg]; exact hspec.2
    · intro z _ w _ h
      change ((k z,z.1),z.2)=((k w,w.1),w.2) at h
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2
  apply (Nat.cast_le.mpr hsub).trans
  exact transformed_fraction_spacing (fun x => x^r) (inversePowerSeparation_pos hr)
    (min_le_left ..) (by positivity) (fun ha hb hc hd => inversePower_separation hr ha hb hc hd)
    H Q (hS.trans_le hSH) hQ

def resonances (S Q : ℕ) (r Z : ℝ) : Finset (ℕ × (ℕ × ℕ)) := by
  classical
  exact ((Ioc S (2*S)) ×ˢ (Icc Q (2*Q) ×ˢ Icc Q (2*Q))).filter
    (fun z => ∃ k : ℤ, |(z.1:ℝ)*((z.2.1:ℝ)/z.2.2)^r-k| ≤ Z)

/-- Spacing of all Fourier resonances, including the nearest-integer
    witness 0. L is any integral upper bound for 1 + (1/2)^r. -/
theorem resonances_card {r Z : ℝ} {S Q L : ℕ} (hr : r < 0) (hZ : 0 ≤ Z) (hZ₁ : Z ≤ 1)
    (hS : 0 < S) (hQ : 0 < Q) (hL : 1+(1/2:ℝ)^r ≤ L) :
    ((resonances S Q r Z).card : ℝ) ≤
      (256/inversePowerSeparation r)*(Z/S)*(L*S:ℕ)^2*(Q:ℝ)^2 +
      16*(L*S:ℕ)*(Q:ℝ)*(2+Real.log (2*(L*S:ℕ))+Real.log (2*(Q:ℝ))) +
      4*(L:ℝ)*(S:ℝ)*(Q:ℝ)^2*Z := by
  classical
  have hs : 0 < (S:ℝ) := by exact_mod_cast hS
  have hs' : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hhalf : 0 < (1/2:ℝ)^r := by positivity
  have hLr : 0 < (L:ℝ) := by linarith
  have hL₁ : 1 ≤ L := by exact_mod_cast (show 1 ≤ (L:ℝ) by linarith)
  have hsL : S ≤ L*S := Nat.le_mul_of_pos_left S hL₁
  let T := ((Ioc S (2*S)) ×ˢ (Icc Q (2*Q) ×ˢ Icc Q (2*Q)))
  have hsub : resonances S Q r Z ⊆ T := by
    intro z hz
    rw [resonances,mem_filter] at hz
    exact hz.1
  have hpos := positiveResonances_card (H := L*S) hr hZ hS hQ hsL
  have htriv : ((resonances S Q r Z).card:ℝ) ≤ 4*(S:ℝ)*(Q:ℝ)^2 := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    dsimp [T]
    simp only [card_product,Nat.card_Ioc,Nat.card_Icc]
    have h₁ : 2*S-S = S := by omega
    have h₂ : 2*Q+1-Q=Q+1 := by omega
    rw [h₁,h₂]
    push_cast
    have hq₁ : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (Q:ℝ)+1)
      (by linarith : (Q:ℝ)+1 ≤ 2*Q) 2) hs.le
    linarith only [h]
  by_cases hsmall : Z < (S:ℝ)*(2:ℝ)^r
  · have hspos : resonances S Q r Z ⊆ positiveResonances S Q (L*S) r Z := by
      intro z hz
      rw [resonances,mem_filter] at hz
      obtain ⟨hz,⟨k,hk⟩⟩ := hz
      obtain ⟨hzs,hzq⟩ := mem_product.mp hz
      obtain ⟨hu,hv⟩ := mem_product.mp hzq
      have hu₀ : 0 < (z.2.1:ℝ) := by exact_mod_cast hQ.trans_le (mem_Icc.mp hu).1
      have hv₀ : 0 < (z.2.2:ℝ) := by exact_mod_cast hQ.trans_le (mem_Icc.mp hv).1
      have huv₁ : z.2.2 ≤ 2*z.2.1 := by have h := (mem_Icc.mp hu).1; have h' := (mem_Icc.mp hv).2; omega
      have huv₂ : z.2.1 ≤ 2*z.2.2 := by have h := (mem_Icc.mp hv).1; have h' := (mem_Icc.mp hu).2; omega
      have ht₁ : 1/2 ≤ (z.2.1:ℝ)/z.2.2 := by
        rw [le_div_iff₀ hv₀]; linarith only [show (z.2.2:ℝ) ≤ 2*z.2.1 by exact_mod_cast huv₁]
      have ht₂ : (z.2.1:ℝ)/z.2.2 ≤ 2 := (div_le_iff₀ hv₀).mpr (by exact_mod_cast huv₂)
      have hv₁ := Real.rpow_le_rpow_of_nonpos (div_pos hu₀ hv₀) ht₂ hr.le
      have hv₂ := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1/2:ℝ)) ht₁ hr.le
      have hslo : (S:ℝ) ≤ z.1 := by exact_mod_cast (mem_Ioc.mp hzs).1.le
      have hshi : (z.1:ℝ) ≤ 2*S := by exact_mod_cast (mem_Ioc.mp hzs).2
      have hzlo := mul_le_mul hslo hv₁ (by positivity) (Nat.cast_nonneg _)
      have hzhi := mul_le_mul hshi hv₂ (by positivity) (by positivity)
      have hkpos : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith only [hsmall,hzlo,(abs_le.mp hk).2])
      have hkup : (k:ℝ) ≤ 2*(L*S:ℕ) := by
        push_cast
        have hbound := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*(S:ℝ) by positivity)
        linarith only [hzhi,(abs_le.mp hk).1,hZ₁,hbound,hs']
      have hcast : (k.toNat:ℝ) = k := by exact_mod_cast (Int.toNat_of_nonneg hkpos.le)
      rw [positiveResonances,mem_filter]
      refine ⟨hz,card_pos.mpr ⟨k.toNat,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
        by exact_mod_cast (show (k.toNat:ℝ) ≤ 2*(L*S:ℕ) by rwa [hcast])⟩,?_⟩⟩⟩
      rwa [hcast]
    exact (Nat.cast_le.mpr (card_le_card hspos)).trans (hpos.trans (le_add_of_nonneg_right (by positivity)))
  · have hzr : 1 ≤ (L:ℝ)*Z := by
      have hbase : (1/2:ℝ)^r*(2:ℝ)^r = 1 := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have h₁ : (2:ℝ)^r ≤ Z := (le_mul_of_one_le_left (by positivity) hs').trans (le_of_not_gt hsmall)
      calc
        _ = (1/2:ℝ)^r*(2:ℝ)^r := hbase.symm
        _ ≤ _ := mul_le_mul (by linarith) h₁ (by positivity) hLr.le
    have hu := mul_le_mul_of_nonneg_left hzr (by positivity : 0 ≤ 4*(S:ℝ)*(Q:ℝ)^2)
    have hp := (Nat.cast_nonneg (positiveResonances S Q (L*S) r Z).card).trans hpos
    apply htriv.trans
    linarith only [hu,hp]

end
end RivatSargos2001
