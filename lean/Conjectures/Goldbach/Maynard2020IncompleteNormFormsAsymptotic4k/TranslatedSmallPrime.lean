import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SquarefreeBox
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoundaryBoxes

namespace MaynardSquarefree

open Finset MaynardFrozenLocal MaynardLocal

noncomputable def translateForm (n m θ H : ℕ) (b : Fin m → ℤ) (a : Fin m → Fin H) : ℤ :=
  form n (θ : ℤ) (fun i => b i + (((a i).val + 1 : ℕ) : ℤ))

noncomputable def translatedDivisibleBox (n m θ H d : ℕ) (b : Fin m → ℤ) :
    Finset (Fin m → Fin H) :=
  univ.filter (fun a => (d : ℤ) ∣ translateForm n m θ H b a)

noncomputable def residuePreimage {m d : ℕ} (H : ℕ) (B : Finset (Fin m → ZMod d)) :
    Finset (Fin m → Fin H) := by
  classical
  exact univ.filter (fun a => residues a ∈ B)

noncomputable def translatedClasses (n m θ d : ℕ) [NeZero d] (b : Fin m → ℤ) :
    Finset (Fin m → ZMod d) := by
  classical
  exact univ.filter (fun x => (fun i => (b i : ZMod d) + x i) ∈ zeroResidues n m θ d)

theorem translatedClasses_card (n m θ d : ℕ) [NeZero d] (b : Fin m → ℤ) :
    (translatedClasses n m θ d b).card = (badGrid n m θ d).card := by
  classical
  rw [← zeroResidues_card n m θ d]
  let e := Equiv.addLeft (fun i : Fin m => (b i : ZMod d))
  apply card_equiv e
  intro a
  simp only [translatedClasses, mem_filter, mem_univ, true_and]
  rfl

theorem translated_box_preimage (n m θ H d : ℕ) [NeZero d] (b : Fin m → ℤ) :
    translatedDivisibleBox n m θ H d b = residuePreimage H (translatedClasses n m θ d b) := by
  classical
  ext a
  have he : ((translateForm n m θ H b a : ℤ) : ZMod d) =
      form n (θ : ZMod d) (fun i => (b i : ZMod d) + (residues a : Fin m → ZMod d) i) := by
    change (Int.castRingHom (ZMod d)) (form _ _ _) = _
    rw [mapped_form]
    congr 1
    · simp
    · funext i; simp [residues]
  simp only [translatedDivisibleBox, residuePreimage, translatedClasses, zeroResidues,
    mem_filter, mem_univ, true_and, ← ZMod.intCast_zmod_eq_zero_iff_dvd, he]

private theorem preimage_complete_lower {m d : ℕ} (hd : 0 < d) (H : ℕ)
    (B : Finset (Fin m → ZMod d)) :
    B.card * (H/d)^m ≤ (residuePreimage H B).card := by
  classical
  rw [residuePreimage, ← sum_card_fiberwise_eq_card_filter]
  calc
    _ = ∑ _v ∈ B, ∏ _i : Fin m, H/d := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro v _
      rw [box_fiber]
      apply prod_le_prod
      intro i _
      rw [residue_fiber_exact hd]
      split_ifs <;> omega

theorem residue_preimage_error {m d : ℕ} (hd : 0 < d) (H : ℕ) (B : Finset (Fin m → ZMod d)) :
    |((residuePreimage H B).card : ℝ) - (B.card : ℝ)/(d : ℝ)^m * (H : ℝ)^m| ≤
      (m : ℝ)*d*(H : ℝ)^(m-1) := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let ρ : ℝ := (B.card : ℝ)/(d : ℝ)^m
  let L : ℕ := d * (H/d)
  let A : ℝ := (residuePreimage H B).card
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hLH : L ≤ H := by dsimp [L]; exact Nat.mul_div_le ..
  have hLr : (L : ℝ) ≤ H := by exact_mod_cast hLH
  have hu : (B.card:ℝ) + (Bᶜ.card:ℝ) = (d:ℝ)^m := by
    have h := card_add_card_compl B
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
    exact_mod_cast h
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := (div_le_one (pow_pos hdpos m)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) Bᶜ.card])
  have hcenter (S : Finset (Fin m → ZMod d)) :
      (S.card : ℝ)/(d : ℝ)^m * (L : ℝ)^m ≤ ((residuePreimage H S).card : ℝ) := by
    calc
      _ = (S.card : ℝ) * ((H/d : ℕ):ℝ)^m := by dsimp [L]; push_cast; rw [mul_pow]; field_simp
      _ ≤ _ := by exact_mod_cast preimage_complete_lower hd H S
  have hρc : (Bᶜ.card : ℝ)/(d : ℝ)^m = 1 - ρ := by
    dsimp [ρ]
    field_simp
    linarith
  have hcompl : residuePreimage H Bᶜ = (residuePreimage H B)ᶜ := by
    ext a
    simp [residuePreimage]
  have hc : ((residuePreimage H Bᶜ).card : ℝ) + A = (H:ℝ)^m := by
    have h := card_compl_add_card (residuePreimage H B)
    rw [← hcompl] at h
    simp only [Fintype.card_fun, Fintype.card_fin] at h
    dsimp [A]
    exact_mod_cast h
  have ha : ρ * (L:ℝ)^m ≤ A := hcenter B
  have hac := hcenter Bᶜ
  rw [hρc] at hac
  have hdif : 0 ≤ (H:ℝ)^m - (L:ℝ)^m := sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hLr _)
  have hscale := mul_nonneg hρ₀ hdif
  have hscale' := mul_le_mul_of_nonneg_right hρ₁ hdif
  have hrem : (H:ℝ) - (L:ℝ) ≤ d := by
    have hsum : (L:ℝ) + ((H % d:ℕ):ℝ) = H := by dsimp [L]; exact_mod_cast Nat.div_add_mod H d
    have hm : ((H % d:ℕ):ℝ) < d := by exact_mod_cast Nat.mod_lt H hd
    linarith
  change |A-ρ*(H:ℝ)^m| ≤ _
  calc
    _ ≤ (H:ℝ)^m - (L:ℝ)^m := by
      rw [abs_le]
      constructor <;> nlinarith only [ha,hac,hc,hscale,hscale']
    _ ≤ |(H:ℝ)^m - (L:ℝ)^m| := le_abs_self _
    _ ≤ |(H:ℝ)-(L:ℝ)| * (m:ℝ) * (max |(H:ℝ)| |(L:ℝ)|)^(m-1) := abs_pow_sub_pow_le ..
    _ ≤ _ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hLr), abs_of_nonneg (Nat.cast_nonneg H),
        abs_of_nonneg (Nat.cast_nonneg L), max_eq_left hLr, mul_comm (m:ℝ) (d:ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrem (Nat.cast_nonneg _)) (by positivity)

theorem translated_density_error (n m θ H d : ℕ) (b : Fin m → ℤ) (hd : 0 < d) :
    |((translatedDivisibleBox n m θ H d b).card : ℝ) - density n m θ d * (H : ℝ)^m| ≤
      (m : ℝ)*d*(H : ℝ)^(m-1) := by
  let : NeZero d := ⟨hd.ne'⟩
  have hh := residue_preimage_error hd H (translatedClasses n m θ d b)
  rw [translatedClasses_card, ← translated_box_preimage] at hh
  exact hh

theorem translated_squarefree_sieve_error (n m θ H d : ℕ) (b : Fin m → ℤ)
    (hd : Squarefree d) (_hdH : d ≤ H) :
    |((translatedDivisibleBox n m θ H d b).card : ℝ) -
      (ArithmeticFunction.prodPrimeFactors (density n m θ) d) * (H : ℝ)^m| ≤
      (m : ℝ)*2^(m-1)*(d : ℝ)*(H : ℝ)^(m-1) := by
  rw [← density_prodPrimeFactors n m θ hd]
  apply (translated_density_error n m θ H d b (Nat.pos_of_ne_zero hd.ne_zero)).trans
  have htwo : (1 : ℝ) ≤ 2^(m-1) := one_le_pow₀ (by norm_num)
  calc
    _ = ((m : ℝ)*1)*(d : ℝ)*(H:ℝ)^(m-1) := by ring
    _ ≤ _ := by gcongr

end MaynardSquarefree

namespace MaynardTranslatedSmall

open Finset Polynomial MaynardSmallNorm MaynardSquarefree

private theorem grid_card_of_lines {m H B : ℕ} (S : Finset (Fin (m+1) → Fin H))
    (hS : ∀ y : Fin m → Fin H, ((univ : Finset (Fin H)).filter (fun i => Fin.cons i y ∈ S)).card ≤ B) :
    S.card ≤ H ^ m * B := by
  classical
  have hmaps : Set.MapsTo (fun (a : Fin (m+1) → Fin H) (j : Fin m) => a j.succ)
      (S : Set _) (↑(univ : Finset (Fin m → Fin H)) : Set (Fin m → Fin H)) := by
    intro a _; exact mem_univ (fun j : Fin m => a j.succ)
  rw [card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _y : Fin m → Fin H, B := by
      apply sum_le_sum
      intro y _
      apply le_trans _ (hS y)
      apply card_le_card_of_injOn (fun a => a 0)
      · intro a ha
        obtain ⟨has, hay⟩ := mem_filter.mp ha
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        change Fin.cons (a 0) y ∈ S
        rw [← (show Fin.tail a = y from hay), Fin.cons_self_tail]
        exact has
      · intro a ha b hb hab
        have ht : Fin.tail a = Fin.tail b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        funext i
        exact Fin.cases hab (fun j => congrFun ht j) i
    _ = _ := by simp

private theorem cardinal_values {H z : ℕ} (p : ℂ[X]) (hn : 0 < p.natDegree) (f : Fin H → ℤ)
    (hp : ∀ i, p.eval ((i.val+1 : ℕ) : ℂ) = (f i : ℂ)) :
    ((univ : Finset (Fin H)).filter (fun i => 2 ≤ f i ∧ f i ≤ z)).card ≤ p.natDegree * z := by
  classical
  let S := (univ : Finset (Fin H)).filter (fun i => 2 ≤ f i ∧ f i ≤ z)
  let T := Icc (2 : ℤ) z
  have hm (i : Fin H) (hi : i ∈ S) : f i ∈ T := mem_Icc.mpr (mem_filter.mp hi).2
  have hf (t : ℤ) (_ : t ∈ T) : (S.filter (fun i => f i = t)).card ≤ p.natDegree := by
    have hd := Polynomial.natDegree_pos_iff_degree_pos.mp hn
    calc
      _ ≤ (p - C (t : ℂ)).roots.toFinset.card := by
        apply card_le_card_of_injOn (fun i : Fin H => ((i.val+1 : ℕ) : ℂ))
        · intro i hi
          apply Multiset.mem_toFinset.mpr
          apply (Polynomial.mem_roots_sub_C hd).mpr
          rw [hp, (mem_filter.mp hi).2]
        · intro i _ j _ hij
          apply Fin.ext
          change (((i.val+1 : ℕ) : ℂ)) = (((j.val+1 : ℕ) : ℂ)) at hij
          exact Nat.add_right_cancel (by exact_mod_cast hij : i.val+1=j.val+1)
      _ ≤ (p - C (t : ℂ)).roots.card := Multiset.toFinset_card_le _
      _ ≤ _ := Polynomial.card_roots_sub_C' hd
  have hT : T.card ≤ z := by simp only [T, Int.card_Icc]; omega
  exact (card_le_mul_card_image_of_maps_to hm _ hf).trans (Nat.mul_le_mul_left _ hT)

private theorem line_polynomial (n m θ H : ℕ) (b : Fin (m+1) → ℤ) (y : Fin m → Fin H) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ ∀ i : Fin H,
      p.eval ((i.val+1 : ℕ) : ℂ) = (translateForm n (m+1) θ H b (Fin.cons i y) : ℂ) := by
  let tail := fun j : Fin m => ((b j.succ + (((y j).val+1 : ℕ) : ℤ) : ℤ) : ℂ)
  let p := (slicePolynomial n θ tail).comp (X + C ((b 0 : ℤ) : ℂ))
  refine ⟨p, (slicePolynomial_monic ..).comp_X_add_C _, ?_, fun i => ?_⟩
  · simp only [p, natDegree_comp, slicePolynomial_degree, natDegree_X_add_C, mul_one]
  · simp only [p, eval_comp, eval_add, eval_X, eval_C, slicePolynomial_eval, translateForm]
    have hm := MaynardFrozenLocal.mapped_form (Int.castRingHom ℂ) (n := n) (θ : ℤ)
      (fun j => b j + (((Fin.cons (α := fun _ => Fin H) i y j).val+1 : ℕ) : ℤ))
    rw [show ((MaynardFrozenLocal.form n (θ : ℤ) (fun j => b j + (((Fin.cons (α := fun _ => Fin H) i y j).val+1 : ℕ) : ℤ)) : ℤ) : ℂ) = _ from hm]
    change (cyclicMatrix n θ (Fin.cons _ tail)).det =
      (cyclicMatrix n θ (fun j => ((b j + (((Fin.cons (α := fun _ => Fin H) i y j).val+1 : ℕ) : ℤ) : ℤ) : ℂ))).det
    congr 2
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Fin.cons_zero, add_comm]
    · simp [Fin.cons_succ, tail]

theorem small_positive_card (n m θ H z : ℕ) (b : Fin m → ℤ) (hn : 0 < n) (hm : 0 < m) :
    ((univ : Finset (Fin m → Fin H)).filter (fun a =>
      2 ≤ translateForm n m θ H b a ∧ translateForm n m θ H b a ≤ z)).card ≤ n*z*H^(m-1) := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.add_one_sub_one, mul_comm (n*z)]
  apply grid_card_of_lines
  intro y
  obtain ⟨p, _, hdeg, heval⟩ := line_polynomial n l θ H b y
  simpa only [Finset.mem_filter, mem_univ, true_and, hdeg] using
    cardinal_values (z := z) p (hdeg ▸ hn) (fun i => translateForm n (l+1) θ H b (Fin.cons i y)) heval

theorem small_abs_card (n m θ H z : ℕ) (b : Fin m → ℤ) (hn : 0 < n) (hm : 0 < m) :
    ((univ : Finset (Fin m → Fin H)).filter (fun a =>
      (translateForm n m θ H b a).natAbs ≤ z^n)).card ≤ H^(m-1)*n*(2*z+1) := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.add_one_sub_one, mul_assoc]
  apply grid_card_of_lines
  intro y
  obtain ⟨p, hmonic, hdeg, heval⟩ := line_polynomial n l θ H b y
  have hb := monic_small_grid p hmonic (hdeg ▸ hn) H z
  rw [hdeg] at hb
  apply (card_le_card ?_).trans hb
  intro i hi
  obtain ⟨_, hv⟩ := mem_filter.mp (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [heval, Complex.norm_intCast]
  have hcast : ((translateForm n (l+1) θ H b (Fin.cons i y)).natAbs : ℝ) ≤ (z : ℝ)^n := by
    exact_mod_cast hv
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hcast

end MaynardTranslatedSmall
