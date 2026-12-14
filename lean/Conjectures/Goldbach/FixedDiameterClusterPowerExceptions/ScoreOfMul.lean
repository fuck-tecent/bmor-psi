import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Gain
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.SparseSquare
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Score
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.TuplePrime
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Euler

/-!
For each separated system of roots, specialize the sieve coefficients
one coordinate at a time. The specialized square has no occurrence of
that slot, so it can be multiplied by its model with a uniform cost.
-/
namespace FixedCluster
open Filter Finset

private theorem poly_weaken {D Z : ℕ} {A B : Finset ℤ} {C C' ε ε' : ℝ} {f : ℤ → ℝ}
    (hf : Poly D Z A C ε f) (hs : A ⊆ B)
    (hc : 0 ≤ C) (hcc : C ≤ C') (he : ε ≤ ε') : Poly D Z B C' ε' f := by
  obtain ⟨c,F,hc₀,hF,hf⟩ := hf
  refine ⟨c,F,hc₀.trans he,fun d hd => ?_,hf⟩
  obtain ⟨ι,s,w,h,hw,hb,hF⟩ := hF d hd
  exact ⟨ι,s,w,h,fun i hi p hp => hs (hw i hi p hp),
    hb.trans (pow_le_pow_left₀ hc hcc _), hF⟩

private theorem level_bounds {X : ℕ} (hX : 1 ≤ X) :
    1 ≤ ⌊(X:ℝ)^(1/1000:ℝ)⌋₊ ∧ ⌊(X:ℝ)^(1/1000:ℝ)⌋₊ ≤ X := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hpow := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/1000:ℝ) ≤ 1)
  rw [Real.rpow_one] at hpow
  constructor
  · exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/1000))
  · exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(1/1000:ℝ))).trans hpow

variable (mul_model : ∀ {D Z Y : ℕ} {A : Finset ℤ} {b : ℤ} {C ε δ : ℝ} {f g : ℤ → ℝ}
    (_hf : Poly D Z A C ε f) (_hg : Poly D Y {b} 1 0 g)
    (_hZ : 1 ≤ Z) (_hY : 1 ≤ Y) (_hC : 0 ≤ C) (_he : ε ≤ 1) (_hd : δ ≤ 1)
    (_hsep : ∀ p : ℕ, p.Prime → D < p → ∀ a ∈ A, ¬ (p : ℤ) ∣ a-b)
    (_hc : corrEuler D (Z*Y) 1 C ≤ 1 + δ),
    Poly D (Z*Y) (insert b A) (4 * (1+3*C)) (ε + 2*δ) (fun n => f n * g n))
include mul_model
theorem score_of_mul (L : ℝ) : ∀ᶠ K : ℕ in atTop, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ X : ℕ in atTop,
      let D := ⌊Real.log X / 100000⌋₊
      let R := ⌊(X:ℝ)^(1/1000:ℝ)⌋₊
      ∀ Y, primorial D ≤ Y → ∀ h : Fin K → ℤ,
        (∀ p : ℕ, p.Prime → D < p → ∀ i j : Fin K, i ≠ j → ¬ (p:ℤ) ∣ h i - h j) →
        Nonempty (Score X D R Y h C ε L) := by
  filter_upwards [gain_eventually L] with K hgain
  have hcost : 0 ≤ squareCost K := by unfold squareCost; positivity
  refine ⟨4 * (1 + 3*squareCost K), by linarith, ?_⟩
  intro C hC ε hε hε₁
  have hsmall : 0 < ε / 4 := by positivity
  have hsmall' : ε / 4 ≤ 1 := by linarith
  filter_upwards [hgain, eventually_ge_atTop 1,
    corrEuler_le_one_add 1 (Nat.cast_nonneg K) hsmall,
    corrEuler_le_one_add 0 hcost hsmall] with X hgX hX heK heC
  intro D R
  let W := primorial D
  obtain ⟨g,hg,hA,hAj⟩ := hgX
  intro Y hY h hsep
  have hR : 1 ≤ R := (level_bounds hX).1
  have hY' : 1 ≤ Y := (Nat.pos_of_ne_zero (primorial_ne_zero D)).trans_le hY
  have hc : ∀ V : ℕ, V ≠ 0 → V ≤ R → corrEuler D R V K ≤ 1 + ε/4 :=
    fun V hn hv => heK R V hn (by simpa only [pow_one] using hv.trans (level_bounds hX).2)
  have hc' : corrEuler D (R^2*Y) 1 (squareCost K) ≤ 1 + ε/4 :=
    heC _ _ one_ne_zero (by simp)
  have hCC : squareCost K ≤ C := by linarith
  let f := nu W R (y g) h
  let fj := fun j => nu W R (yj W R g j) h
  have hp : Poly D (R^2) (univ.image h) (squareCost K) (ε/4) f :=
    poly_nu (y_nonneg hg.nonneg) (y_anti hg.nonneg hg.anti)
      (fun _ _ _ i _ => mem_image_of_mem h (mem_univ i)) hA hsep hsmall.le hsmall' hc
  have hsub (j : Fin K) : (univ.erase j).image h ⊆ univ.image h :=
    image_mono h (erase_subset _ _)
  have hpj (j : Fin K) :
      Poly D (R^2) ((univ.erase j).image h) (squareCost K) (ε/4) (fj j) := by
    refine poly_nu (yj_nonneg hg.nonneg W R j) (yj_anti hg.nonneg hg.anti j)
      ?_ (hAj j).1 hsep hsmall.le hsmall' hc
    intro d _ hn i hi
    have hij : i ≠ j := fun he => hi (he.symm ▸ yj_slot hn)
    exact mem_image_of_mem h (mem_erase.mpr ⟨hij,mem_univ _⟩)
  refine ⟨⟨f, fj, (fun j n => fj j n * modelPoly D Y (h j) n),
    (fun j => sieveA W R (yj W R g j) / sieveA W R (y (K:=K) g)),
    nu_nonneg W R _ h, poly_weaken hp (Subset.refl _) hcost hCC (by linarith),
    (fun j => poly_weaken (hpj j) (hsub j) hcost hCC (by linarith)),
    ?_, (fun j => div_nonneg (hAj j).1.le hA.le), ?_, ?_, ?_⟩⟩
  · intro j
    have hsep' : ∀ p : ℕ, p.Prime → D < p →
        ∀ a ∈ (univ.erase j).image h, ¬ (p:ℤ) ∣ a - h j := by
      intro p hpp hD a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hsep p hpp hD i j (mem_erase.mp hi).1
    have hsub' : insert (h j) ((univ.erase j).image h) ⊆ univ.image h :=
      insert_subset (mem_image_of_mem h (mem_univ j)) (hsub j)
    exact poly_weaken (mul_model (hpj j) (model_poly D Y (h j))
      (one_le_pow₀ hR) hY' hcost hsmall' hsmall' hsep' hc') hsub'
      (by positivity) hC (by linarith)
  · intro j
    rw [mul_right_comm (K:ℝ), ← mul_div_assoc, le_div_iff₀ hA]
    exact (hAj j).2
  · intro j t a hra ht
    dsimp only [f, fj]
    rw [mul_comm _ (PrimeMid.w a), w_mul_nu hra g h t j ht (hAj j).1,
      mul_comm (PrimeMid.w a)]
  · intro j t a ht ha
    rw [model_eq_mul hY ha ht, mul_left_comm]

end FixedCluster
