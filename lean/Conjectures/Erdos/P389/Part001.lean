import Conjectures.Erdos.P389.Part000


              
section
                                                                            
                                                                                  

                                                                       
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_cauchy {A : Type*} [CommRing A] [Algebra ℝ A]
    (E : A →ₗ[ℝ] ℝ) (hpos : ∀ x : A, 0 ≤ E (x ^ 2)) (x y : A) :
    E (x * y) ^ 2 ≤ E (x ^ 2) * E (y ^ 2) := by
  have hp (t : ℝ) :
      0 ≤ E (x ^ 2) * (t * t) + (2 * E (x * y)) * t + E (y ^ 2) := by
    have ht := hpos (t • x + y)
    rw [show (t • x + y) ^ 2 = (t * t) • x ^ 2 + (2 * t) • (x * y) + y ^ 2 by
      simp only [Algebra.smul_def, map_mul, map_ofNat]
      ring, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ht
    linarith only [ht]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

                                                                       
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_variance {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (E : A →ₗ[ℝ] ℝ) (T : Finset ι) (R : ι → A) (D c : ℝ)
    (hdiag : ∀ i ∈ T, E (R i ^ 2) ≤ D)
    (hoff : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → E (R i * R j) ≤ c) :
    E ((∑ i ∈ T, R i) ^ 2) ≤ (T.card : ℝ) * (D + ((T.card : ℝ) - 1) * c) := by
  classical
  rw [sq, Finset.sum_mul, map_sum]
  calc
    _ ≤ ∑ _i ∈ T, (D + ((T.card : ℝ) - 1) * c) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [Finset.mul_sum, map_sum, ← Finset.add_sum_erase T (fun j => E (R i * R j)) hi]
      refine add_le_add (by simpa only [sq] using hdiag i hi) ?_
      calc
        _ ≤ ∑ _j ∈ T.erase i, c := by
          refine Finset.sum_le_sum ?_
          intro j hj
          obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
          exact hoff i hi j hj' hne.symm
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
            Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

                                                                          
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_gap {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (E : A →ₗ[ℝ] ℝ) (hpos : ∀ x : A, 0 ≤ E (x ^ 2))
    (T : Finset ι) (hT : T.Nonempty) (Y : A) (R : ι → A) (D c δ : ℝ)
    (hδ : 0 ≤ δ)
    (hgap : ∀ i ∈ T, δ ≤ E (Y * R i))
    (hdiag : ∀ i ∈ T, E (R i ^ 2) ≤ D)
    (hoff : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → E (R i * R j) ≤ c) :
    (T.card : ℝ) * δ ^ 2 ≤ E (Y ^ 2) * (D + ((T.card : ℝ) - 1) * c) := by
  have hcard : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
  have hsum : (T.card : ℝ) * δ ≤ E (Y * ∑ i ∈ T, R i) := by
    rw [Finset.mul_sum, map_sum]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum hgap : ∑ _i ∈ T, δ ≤ ∑ i ∈ T, E (Y * R i))
  refine le_of_mul_le_mul_left ?_ hcard
  calc
    _ = ((T.card : ℝ) * δ) ^ 2 := by ring
    _ ≤ E (Y * ∑ i ∈ T, R i) ^ 2 := pow_le_pow_left₀ (mul_nonneg hcard.le hδ) hsum 2
    _ ≤ E (Y ^ 2) * E ((∑ i ∈ T, R i) ^ 2) :=
      erdos389_entropy_cauchy E hpos Y _
    _ ≤ E (Y ^ 2) * ((T.card : ℝ) * (D + ((T.card : ℝ) - 1) * c)) :=
      mul_le_mul_of_nonneg_left (erdos389_entropy_variance E T R D c hdiag hoff) (hpos Y)
    _ = _ := by ring

                                                                            
                                                                           
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_terminal {A ι : Type*} [CommRing A] [Algebra ℝ A] [LinearOrder ι]
    (E : A →ₗ[ℝ] ℝ) (hpos : ∀ x : A, 0 ≤ E (x ^ 2))
    (T : Finset ι) (hT : T.Nonempty) (Y : A) (B V : ι → A) (D m u ε : ℝ)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hu : 2 * ε ≤ u)
    (hmass : E (Y ^ 2) ≤ m)
    (hlower : ∀ i ∈ T, u - ε ≤ E (Y * B i))
    (hsmall : ∀ i ∈ T, E (Y * V i) ≤ ε)
    (hsecond : ∀ i ∈ T, E (V i ^ 2) ≤ D)
    (hproj : ∀ i ∈ T, ∀ j ∈ T, -ε ≤ E ((V i - B i) * B j))
    (hsample : ∀ i ∈ T, ∀ j ∈ T, i < j → E ((V i - B i) * V j) ≤ ε) :
    (T.card : ℝ) * (u - 2 * ε) ^ 2 ≤ m * (D + 2 * T.card * ε) := by
  let R (i : ι) := B i - V i
  have hgap (i : ι) (hi : i ∈ T) : u - 2 * ε ≤ E (Y * R i) := by
    dsimp only [R]
    rw [mul_sub, map_sub]
    linarith only [hlower i hi, hsmall i hi]
  have hdiag (i : ι) (hi : i ∈ T) : E (R i ^ 2) ≤ D + 2 * ε := by
    rw [show R i ^ 2 = V i ^ 2 - B i ^ 2 - 2 • ((V i - B i) * B i) by
      dsimp only [R]
      rw [two_smul]
      ring, map_sub, map_sub, two_smul, map_add]
    linarith only [hsecond i hi, hpos (B i), hproj i hi i hi]
  have hpairs (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ T) (hij : i < j) :
      E (R i * R j) ≤ 2 * ε := by
    rw [show R i * R j = (V i - B i) * V j - (V i - B i) * B j by
      dsimp only [R]
      ring, map_sub]
    linarith only [hsample i hi j hj hij, hproj i hi j hj]
  have hoff (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ T) (hne : i ≠ j) :
      E (R i * R j) ≤ 2 * ε := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hpairs i hi j hj hij
    · rw [mul_comm]
      exact hpairs j hj i hi hji
  calc
    _ ≤ E (Y ^ 2) * (D + 2 * ε + ((T.card : ℝ) - 1) * (2 * ε)) :=
      erdos389_entropy_gap E hpos T hT Y R _ _ _ (sub_nonneg.mpr hu) hgap hdiag hoff
    _ = E (Y ^ 2) * (D + 2 * T.card * ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def erdos389_entropy_sum {Ω : Type*} (U : Finset Ω) (w : Ω → ℝ) :
    (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x ∈ U, w x * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

                                                                           
                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_finite {Ω ι : Type*} [LinearOrder ι]
    (U : Finset Ω) (T : Finset ι) (hT : T.Nonempty)
    (w Y : Ω → ℝ) (B V : ι → Ω → ℝ) (D u ε : ℝ)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hu : 2 * ε ≤ u)
    (hw : ∀ x ∈ U, 0 ≤ w x) (hY : ∀ x ∈ U, 0 ≤ Y x ∧ Y x ≤ 1)
    (hmass : ∑ x ∈ U, w x ≤ 1 + ε)
    (hlower : ∀ i ∈ T, u - ε ≤ ∑ x ∈ U, w x * (Y x * B i x))
    (hsmall : ∀ i ∈ T, ∑ x ∈ U, w x * (Y x * V i x) ≤ ε)
    (hsecond : ∀ i ∈ T, ∑ x ∈ U, w x * (V i x ^ 2) ≤ D)
    (hproj : ∀ i ∈ T, ∀ j ∈ T, -ε ≤ ∑ x ∈ U, w x * ((V i x - B i x) * B j x))
    (hsample : ∀ i ∈ T, ∀ j ∈ T, i < j →
      ∑ x ∈ U, w x * ((V i x - B i x) * V j x) ≤ ε) :
    (T.card : ℝ) * (u - 2 * ε) ^ 2 ≤ (1 + ε) * (D + 2 * T.card * ε) := by
  have hpos (f : Ω → ℝ) : 0 ≤ erdos389_entropy_sum U w (f ^ 2) := by
    change 0 ≤ ∑ x ∈ U, w x * f x ^ 2
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have hy2 : erdos389_entropy_sum U w (Y ^ 2) ≤ 1 + ε := by
    change ∑ x ∈ U, w x * Y x ^ 2 ≤ 1 + ε
    refine le_trans (Finset.sum_le_sum ?_) hmass
    intro x hx
    exact mul_le_of_le_one_right (hw x hx) (pow_le_one₀ (hY x hx).1 (hY x hx).2)
  exact erdos389_entropy_terminal (erdos389_entropy_sum U w) hpos T hT Y B V D (1 + ε)
    u ε hD hε hu hy2 hlower hsmall hsecond hproj hsample

                                                                           
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_exact {A ι : Type*} [CommRing A] [Algebra ℝ A] [LinearOrder ι]
    (E : A →ₗ[ℝ] ℝ) (hpos : ∀ x : A, 0 ≤ E (x ^ 2))
    (T : Finset ι) (hT : T.Nonempty) (Y : A) (B V : ι → A) (μ σ l : ℝ)
    (hμ : 0 < μ) (hσ : 0 < σ) (hl : 0 < l)
    (hmass : E (Y ^ 2) ≤ 1)
    (hlower : ∀ i ∈ T, μ * σ / 2 ≤ E (Y * B i))
    (hsmall : ∀ i ∈ T, E (Y * V i) = 0)
    (hsecond : ∀ i ∈ T, E (V i ^ 2) ≤ 1 + 1 / l)
    (hproj : ∀ i ∈ T, ∀ j ∈ T, E ((V i - B i) * B j) = 0)
    (hsample : ∀ i ∈ T, ∀ j ∈ T, i < j → E ((V i - B i) * V j) = 0) :
    (T.card : ℝ) * (μ * σ / 2) ^ 2 ≤ 1 + 1 / l := by
  have h := erdos389_entropy_terminal E hpos T hT Y B V (1 + 1 / l) 1 (μ * σ / 2) 0
    (by positivity) le_rfl (by rw [mul_zero]; positivity) hmass
    (by simpa only [sub_zero] using hlower) (fun i hi => (hsmall i hi).le) hsecond
    (fun i hi j hj => by rw [neg_zero, hproj i hi j hj])
    (fun i hi j hj hij => (hsample i hi j hj hij).le)
  simpa only [mul_zero, sub_zero, add_zero, one_mul] using h

                                                                           
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_finite_threshold (J : ℕ) (D u ε : ℝ)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hε₂ : 4 * ε ≤ u)
    (hε₃ : 32 * ε ≤ u ^ 2)
    (h : (J : ℝ) * (u - 2 * ε) ^ 2 ≤ (1 + ε) * (D + 2 * J * ε)) :
    (J : ℝ) * u ^ 2 ≤ 16 * D := by
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ u / 2) (by linarith : u / 2 ≤ u - 2 * ε) 2)
    (Nat.cast_nonneg (α := ℝ) J)
  have h₂ := mul_le_mul_of_nonneg_right (by linarith : 1 + ε ≤ 2)
    (by positivity : 0 ≤ D + 2 * (J : ℝ) * ε)
  have h₃ := mul_le_mul_of_nonneg_left hε₃ (Nat.cast_nonneg (α := ℝ) J)
  linarith only [h, h₁, h₂, h₃]

                                                                    
                                                                         
                                                                        
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_weighted_projection
    {A ι : Type*} [CommRing A] [Algebra ℝ A] [LinearOrder ι]
    (E : A →ₗ[ℝ] ℝ) (Z : Subalgebra ℝ A) (Compress : ι → A → Prop)
    (ν : A) (B V : ι → A)
    (hB : ∀ i, B i ∈ Z)
    (hmarginal : ∀ z ∈ Z, E ((ν - 1) * z) = 0)
    (hproject : ∀ i, ∀ z ∈ Z, E ((V i - B i) * z) = 0)
    (hcomp₁ : ∀ i, ∀ z ∈ Z, Compress i ((ν - 1) * z))
    (hcomp₂ : ∀ i j, i < j → Compress j (ν * (V i - B i)))
    (hsample : ∀ i g, Compress i g → (∀ z ∈ Z, E (g * z) = 0) → E (g * V i) = 0) :
    (∀ i, ∀ z ∈ Z, E (ν * ((V i - B i) * z)) = 0) ∧
    (∀ i j, i < j → E (ν * ((V i - B i) * V j)) = 0) := by
  have hzero (i : ι) (z : A) (hz : z ∈ Z) : E (ν * ((V i - B i) * z)) = 0 := by
    have hs := hsample i _ (hcomp₁ i z hz) (by
      intro q hq
      rw [mul_assoc]
      exact hmarginal _ (Z.mul_mem hz hq))
    have hb := hmarginal _ (Z.mul_mem (hB i) hz)
    rw [show ν * ((V i - B i) * z) =
        (ν - 1) * z * V i - (ν - 1) * (B i * z) + (V i - B i) * z by ring,
      map_add, map_sub, hs, hb, hproject i z hz]
    norm_num
  refine ⟨hzero, ?_⟩
  intro i j hij
  rw [← mul_assoc]
  exact hsample j _ (hcomp₂ i j hij) (fun z hz => by rw [mul_assoc]; exact hzero i z hz)

                                                                        
                                                                   
                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_zero
    {A : Type*} [CommRing A] [Algebra ℝ A] (Y : A) (μ σ l : ℝ)
    (hμ : 0 < μ) (hσ : 0 ≤ σ) (hl : 0 < l)
    (hfamilies : ∀ N : ℕ, ∃ J : ℕ, N < J ∧
      ∃ (E : A →ₗ[ℝ] ℝ) (B V : Fin J → A),
        (∀ x : A, 0 ≤ E (x ^ 2)) ∧ E (Y ^ 2) ≤ 1 ∧
        (∀ i, μ * σ / 2 ≤ E (Y * B i)) ∧
        (∀ i, E (Y * V i) = 0) ∧
        (∀ i, E (V i ^ 2) ≤ 1 + 1 / l) ∧
        (∀ i j, E ((V i - B i) * B j) = 0) ∧
        (∀ i j, i < j → E ((V i - B i) * V j) = 0)) :
    σ = 0 := by
  by_contra hne
  have hσ' : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hne)
  have hsig : 0 < (μ * σ / 2) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + 1 / l) / (μ * σ / 2) ^ 2)
  obtain ⟨J, hJ, E, B, V, hpos, hm, hlo, hsm, hsec, hpr, hs⟩ := hfamilies N
  have hj0 : 0 < J := lt_of_le_of_lt (Nat.zero_le _) hJ
  have ht : (Finset.univ : Finset (Fin J)).Nonempty :=
    ⟨⟨0, hj0⟩, Finset.mem_univ _⟩
  have hb := erdos389_entropy_exact E hpos Finset.univ ht Y B V μ σ l hμ hσ' hl hm
    (fun i _ => hlo i) (fun i _ => hsm i) (fun i _ => hsec i)
    (fun i _ j _ => hpr i j) (fun i _ j _ => hs i j)
  simp only [Finset.card_univ, Fintype.card_fin] at hb
  have hlt : (N : ℝ) < J := by exact_mod_cast hJ
  exact (not_lt.mpr hb) ((div_lt_iff₀ hsig).mp (lt_trans hN hlt))

                                                                      
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_factorial
    {A : Type*} [CommRing A] [Algebra ℝ A] [PartialOrder A] [IsOrderedRing A]
    (E : A →ₗ[ℝ] ℝ) (hE : Monotone E) (V ω : A) (L l : ℝ)
    (hl : 0 < l) (hL : l ≤ L)
    (hV : 0 ≤ V ∧ V ≤ L⁻¹ • ω)
    (hfirst : E ω = L) (hsecond : E (ω * (ω - 1)) ≤ L ^ 2) :
    E (V ^ 2) ≤ 1 + 1 / l := by
  have hL' := lt_of_lt_of_le hl hL
  have hω : E (ω ^ 2) ≤ L ^ 2 + L := by
    rw [show ω ^ 2 = ω * (ω - 1) + ω by ring, map_add, hfirst]
    exact add_le_add_left hsecond _
  calc
    _ ≤ E ((L⁻¹ • ω) ^ 2) := hE (pow_le_pow_left₀ hV.1 hV.2 2)
    _ = L⁻¹ ^ 2 * E (ω ^ 2) := by rw [smul_pow, map_smul, smul_eq_mul]
    _ ≤ L⁻¹ ^ 2 * (L ^ 2 + L) := mul_le_mul_of_nonneg_left hω (sq_nonneg _)
    _ = 1 + 1 / L := by field_simp
    _ ≤ _ := by gcongr

                                                                           
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_null
    {A : Type*} [CommRing A] [Algebra ℝ A] [PartialOrder A] [IsOrderedRing A]
    (E : A →ₗ[ℝ] ℝ) (hE : Monotone E)
    (hpos : ∀ x : A, 0 ≤ E (x ^ 2)) (Y S ν : A)
    (hY : 0 ≤ Y ∧ Y ≤ 1) (hS : 0 ≤ S ∧ S ≤ 1) (hYS : E (Y * S) = 0) :
    E (ν * (Y * S)) = 0 := by
  have hc := erdos389_entropy_cauchy E hpos ν (Y * S)
  have hsq : (Y * S) ^ 2 ≤ Y * S := by
    rw [sq]
    exact mul_le_of_le_one_right (mul_nonneg hY.1 hS.1)
      ((mul_le_of_le_one_right hY.1 hS.2).trans hY.2)
  have hz : E ((Y * S) ^ 2) = 0 :=
    le_antisymm ((hE hsq).trans hYS.le) (hpos _)
  rw [hz, mul_zero] at hc
  exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))

                                                                     
                                                                       
                                                                        
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Erdos389EntropyBands
    {A : Type*} [CommRing A] [Algebra ℝ A] [PartialOrder A] [IsOrderedRing A]
    (E : A →ₗ[ℝ] ℝ) (Y S : A) (μ l : ℝ) (J : ℕ) where
  Z : Subalgebra ℝ A
  admissible : A → Prop
  Compress : Fin J → A → Prop
  L : Fin J → ℝ
  ω : Fin J → A
  V : Fin J → A
  B : Fin J → A
  mass : ∀ i, l ≤ L i
  majorant : ∀ i, 0 ≤ V i ∧ V i ≤ (L i)⁻¹ • ω i
  mean : ∀ i, E (V i) = E S
  structured : ∀ i, B i ∈ Z
  bounded : ∀ i, 0 ≤ B i ∧ B i ≤ 1
  projection : ∀ i, ∀ z ∈ Z, E ((V i - B i) * z) = 0
  first : ∀ ν, admissible ν → ∀ i, E (ν * ω i) = L i
  second : ∀ ν, admissible ν → ∀ i, E (ν * (ω i * (ω i - 1))) ≤ L i ^ 2
  transport : ∀ i, E (Y * V i) = E (Y * S)
  nonnegative : ∀ ν, admissible ν → 0 ≤ ν
  marginal : ∀ ν, admissible ν → ∀ z ∈ Z, E ((ν - 1) * z) = 0
  compress₁ : ∀ ν, admissible ν → ∀ i, ∀ z ∈ Z, Compress i ((ν - 1) * z)
  compress₂ : ∀ ν, admissible ν → ∀ i j, i < j → Compress j (ν * (V i - B i))
  sample : ∀ i g, Compress i g → (∀ z ∈ Z, E (g * z) = 0) → E (g * V i) = 0
  starter : ∀ T : Fin J → A, (∀ i, T i ∈ Z) → (∀ i, 0 ≤ T i ∧ T i ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∃ ν, admissible ν ∧
      ∀ i, |E (ν * (Y * T i)) - μ * E (T i)| ≤ ε

                                                                 
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_no_exception
    {A : Type*} [CommRing A] [Algebra ℝ A] [PartialOrder A] [IsOrderedRing A]
    (E : A →ₗ[ℝ] ℝ) (hE : Monotone E) (hOne : E 1 = 1)
    (hSq : ∀ x : A, 0 ≤ x ^ 2) (Y S : A) (μ l : ℝ) (hμ : 0 < μ) (hl : 0 < l)
    (hY : 0 ≤ Y ∧ Y ≤ 1) (hS : 0 ≤ S ∧ S ≤ 1) (hYS : E (Y * S) = 0)
    (hbands : ∀ N : ℕ, ∃ J : ℕ, N < J ∧ Nonempty (Erdos389EntropyBands E Y S μ l J)) :
    E S = 0 := by
  have hpos (x : A) : 0 ≤ E (x ^ 2) := by simpa using hE (hSq x)
  have hσ : 0 ≤ E S := by simpa using hE hS.1
  rcases hσ.eq_or_lt with h | h
  · exact h.symm
  refine erdos389_entropy_zero Y μ (E S) l hμ hσ hl ?_
  intro N
  obtain ⟨J, hJ, ⟨P⟩⟩ := hbands N
  obtain ⟨ν, hν, hstarter⟩ := P.starter P.B P.structured P.bounded (μ * E S / 2)
    (by positivity)
  let F : A →ₗ[ℝ] ℝ := E.comp (LinearMap.mul ℝ A ν)
  have hF : Monotone F := fun _ _ hab => hE (mul_le_mul_of_nonneg_left hab (P.nonnegative ν hν))
  have hFpos (x : A) : 0 ≤ F (x ^ 2) := by simpa using hF (hSq x)
  have hFone : F 1 = 1 := by
    have he := P.marginal ν hν 1 P.Z.one_mem
    rw [mul_one, map_sub, hOne] at he
    change E (ν * 1) = 1
    rw [mul_one]
    exact sub_eq_zero.mp he
  have hYmass : F (Y ^ 2) ≤ 1 := (hF (pow_le_one₀ hY.1 hY.2)).trans hFone.le
  obtain ⟨hproj, hsample⟩ := erdos389_entropy_weighted_projection E P.Z P.Compress ν P.B P.V
    P.structured (P.marginal ν hν) P.projection (P.compress₁ ν hν) (P.compress₂ ν hν) P.sample
  refine ⟨J, hJ, F, P.B, P.V, hFpos, hYmass, ?_, ?_, ?_,
    fun i j => hproj i _ (P.structured j), hsample⟩
  · intro i
    have hm := P.projection i 1 P.Z.one_mem
    rw [mul_one, map_sub, P.mean i] at hm
    have hi := (abs_le.mp (hstarter i)).1
    rw [← sub_eq_zero.mp hm] at hi
    change μ * E S / 2 ≤ E (ν * (Y * P.B i))
    linarith only [hi]
  · intro i
    let G : A →ₗ[ℝ] ℝ := E.comp (LinearMap.mul ℝ A (Y * P.V i))
    have hg (x : A) : 0 ≤ G (x^2) := by
      change 0 ≤ E (Y * P.V i * x^2)
      simpa using hE (mul_nonneg (mul_nonneg hY.1 (P.majorant i).1) (hSq x))
    have hg1 : G 1 = 0 := by
      change E (Y * P.V i * 1) = 0
      rw [mul_one,P.transport,hYS]
    have hc := erdos389_entropy_cauchy G hg 1 ν
    rw [one_mul,one_pow,hg1,zero_mul] at hc
    change E (ν * (Y * P.V i)) = 0
    rw [mul_comm]
    exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
  · intro i
    exact erdos389_entropy_factorial F hF (P.V i) (P.ω i) (P.L i) l hl (P.mass i)
      (P.majorant i) (P.first ν hν i) (P.second ν hν i)

                                                                          
                                                                        
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erdos389_entropy_positive_shift
    {A : Type*} [CommRing A] [Algebra ℝ A] [PartialOrder A] [IsOrderedRing A]
    (E : A →ₗ[ℝ] ℝ) (hE : Monotone E) (hOne : E 1 = 1)
    (hSq : ∀ x : A, 0 ≤ x ^ 2) (Y F : A) (μ l : ℝ) (hμ : 0 < μ) (hl : 0 < l)
    (hY : 0 ≤ Y ∧ Y ≤ 1) (hF : 0 ≤ F ∧ F ≤ 1)
    (Z : Subalgebra ℝ A) (hZ : F ∈ Z) (hproj : ∀ z ∈ Z, E ((Y - F) * z) = 0)
    (T : ℤ → A →ₐ[ℝ] A)
    (hmono : ∀ i, Monotone (T i)) (hinv : ∀ i x, E (T i x) = E x)
    (hback : ∀ i, T (-i) (T i F) = F) (hTZ : ∀ i, ∀ z ∈ Z, T i z ∈ Z)
    (hbands : ∀ S ∈ Z, 0 ≤ S ∧ S ≤ 1 → ∀ N : ℕ, ∃ J : ℕ, N < J ∧
      Nonempty (Erdos389EntropyBands E Y S μ l J))
    (I : Finset ℤ)
    (hcorr : E (∏ i ∈ I, T i Y) = E (∏ i ∈ I, T i F)) :
    0 < E (∏ i ∈ I, T i Y) := by
  rw [hcorr]
  clear hcorr
  have ht (i : ℤ) (x : A) (hx : 0 ≤ x ∧ x ≤ 1) : 0 ≤ T i x ∧ T i x ≤ 1 :=
    ⟨by simpa using hmono i hx.1, by simpa using hmono i hx.2⟩
  induction I using Finset.induction_on with
  | empty => simp [hOne]
  | @insert i I hi ih =>
    let P := ∏ j ∈ I, T j F
    let S := T (-i) P
    have hP : 0 ≤ P ∧ P ≤ 1 :=
      ⟨Finset.prod_nonneg (fun j _ => (ht j F hF).1),
        Finset.prod_le_one₀ (fun j _ => (ht j F hF).1) (fun j _ => (ht j F hF).2)⟩
    have hS : 0 ≤ S ∧ S ≤ 1 := ht (-i) _ hP
    have hSZ : S ∈ Z :=
      hTZ (-i) _ (Z.prod_mem (fun j _ => hTZ j F hZ))
    have hpos : 0 < E S := (hinv (-i) P).symm ▸ ih
    rw [Finset.prod_insert hi, ← hinv (-i), map_mul, hback]
    change 0 < E (F * S)
    have hn : 0 ≤ E (F * S) := by simpa using hE (mul_nonneg hF.1 hS.1)
    refine lt_of_le_of_ne hn ?_
    intro he
    have hh := hproj S hSZ
    rw [sub_mul, map_sub, ← he, sub_zero] at hh
    exact hpos.ne' (erdos389_entropy_no_exception E hE hOne hSq Y S μ l hμ hl hY hS hh
      (hbands S hSZ hS))
end

              
section
open Finset Function
open scoped BigOperators

section

variable {ι Ω α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_box_outer (A : (Ω → ℝ) →ₗ[ℝ] ℝ) :
    (Ω → (ι → α) → (ι → α) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := A (fun ω => 𝔼 x, 𝔼 y, f ω x y)
  map_add' f g := by
    simp only [Pi.add_apply, Finset.expect_add_distrib]
    exact map_add A (fun ω => 𝔼 x, 𝔼 y, f ω x y) (fun ω => 𝔼 x, 𝔼 y, g ω x y)
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_expect]
    exact map_smul A c (fun ω => 𝔼 x, 𝔼 y, f ω x y)

omit [Nonempty α] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_outer_pos (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (f : Ω → (ι → α) → (ι → α) → ℝ) : 0 ≤ e396_box_outer A (f^2) := by
  change 0 ≤ A _
  rw [← map_zero A]
  apply hA
  intro ω
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_box_form (A : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (f : Ω → Finset ι → (ι → α) → ℝ) : ℝ :=
  A (fun ω => 𝔼 x, 𝔼 y, ∏ T, f ω T (e396_box_corner x y T))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_box_side (i : ι) (f : Ω → Finset ι → (ι → α) → ℝ)
    (ω : Ω) (x y : ι → α) : ℝ :=
  𝔼 u : ι → α, ∏ T ∈ (univ.erase i).powerset,
    f ω T (update (e396_box_corner x y T) i (u i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_split (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (i : ι)
    (f : Ω → Finset ι → (ι → α) → ℝ) :
    e396_box_form A f = e396_box_outer A (e396_box_side i f *
      e396_box_side i (fun ω T => f ω (insert i T))) := by
  change A _ = A _
  congr 1
  funext ω
  let G (x y : ι → α) := ∏ T, f ω T (e396_box_corner x y T)
  change (𝔼 x, 𝔼 y, G x y) = _
  have hu (x : ι → α) : (𝔼 y, G x y) = 𝔼 y, 𝔼 v : ι → α, G x (update y i (v i)) :=
    (e396_update_avg i (G x)).symm
  rw [← e396_update_avg i (fun x => 𝔼 y, G x y)]
  apply Finset.expect_congr rfl
  intro x _
  simp only [hu]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  simp only [Pi.mul_apply,e396_box_side,Finset.expect_mul_expect]
  apply Finset.expect_congr rfl
  intro u _
  apply Finset.expect_congr rfl
  intro v _
  unfold G
  have hs : (univ : Finset (Finset ι)) = (insert i (univ.erase i)).powerset := by simp
  rw [hs, Finset.prod_powerset_insert (notMem_erase i univ)]
  congr 1
  · apply Finset.prod_congr rfl
    intro T hT
    have hnot := Finset.notMem_of_mem_powerset_of_notMem hT (notMem_erase i univ)
    congr 1
    funext j
    by_cases hj : j = i <;> simp [e396_box_corner,hj,hnot]
  · apply Finset.prod_congr rfl
    intro T _
    congr 1
    funext j
    by_cases hj : j = i <;> simp [e396_box_corner,hj]

omit [Nonempty α] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_side_erase (i : ι) (f : Ω → Finset ι → (ι → α) → ℝ) :
    e396_box_side i (fun ω T => f ω (T.erase i)) = e396_box_side i f := by
  funext ω x y
  unfold e396_box_side
  apply Finset.expect_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro T hT
  dsimp only
  rw [Finset.erase_eq_of_notMem
    (Finset.notMem_of_mem_powerset_of_notMem hT (notMem_erase i univ))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_form_square (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (i : ι)
    (f : Ω → Finset ι → (ι → α) → ℝ) :
    e396_box_form A f ^ 2 ≤ e396_box_form A (fun ω T => f ω (T.erase i)) *
      e396_box_form A (fun ω T => f ω (insert i T)) := by
  have he (T : Finset ι) : (insert i T).erase i = T.erase i := by simp
  rw [e396_box_split A i, e396_box_split A i, e396_box_split A i]
  simp only [he,e396_box_side_erase,insert_idem,← sq]
  exact erdos389_entropy_cauchy _ (e396_box_outer_pos A hA) _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_form_nonneg [Nonempty ι] (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (f : Ω → (ι → α) → ℝ) : 0 ≤ e396_box_form A (fun ω _ => f ω) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [e396_box_split A i,← sq]
  exact e396_box_outer_pos A hA _

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_gcs_aux (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (S : Finset ι) (f : Ω → Finset ι → (ι → α) → ℝ) :
    |e396_box_form A f| ^ (2 ^ S.card) ≤
      ∏ T ∈ S.powerset, |e396_box_form A (fun ω U => f ω ((U \ S) ∪ T))| := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    let f₀ := fun ω (T : Finset ι) => f ω (T.erase i)
    let f₁ := fun ω (T : Finset ι) => f ω (insert i T)
    have hc : e396_box_form A f ^ 2 ≤ |e396_box_form A f₀| * |e396_box_form A f₁| := by
      rw [← abs_mul]
      exact (e396_box_form_square A hA i f).trans (le_abs_self _)
    rw [card_insert_of_notMem hi, pow_succ' (2:ℕ) S.card, pow_mul, sq_abs,
      Finset.prod_powerset_insert hi]
    refine (pow_le_pow_left₀ (sq_nonneg _) hc (2 ^ S.card)).trans ?_
    rw [mul_pow]
    refine (mul_le_mul (ih f₀) (ih f₁) (by positivity)
      (prod_nonneg fun _ _ => abs_nonneg _)).trans_eq ?_
    congr 1
    · apply Finset.prod_congr rfl
      intro T hT
      have hnot := Finset.notMem_of_mem_powerset_of_notMem hT hi
      have he (U : Finset ι) : ((U \ S) ∪ T).erase i = (U \ insert i S) ∪ T := by
        ext j
        by_cases hj : j = i <;> simp [hj,hnot]
      simp only [f₀,he]
    · apply Finset.prod_congr rfl
      intro T _
      have he (U : Finset ι) : insert i ((U \ S) ∪ T) = (U \ insert i S) ∪ insert i T := by
        ext j
        by_cases hj : j = i <;> simp [hj]
      simp only [f₁,he]

                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_gcs [Nonempty ι] (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (f : Ω → Finset ι → (ι → α) → ℝ) :
    |e396_box_form A f| ^ (2 ^ Fintype.card ι) ≤
      ∏ T, e396_box_form A (fun ω _ => f ω T) := by
  have h := e396_box_gcs_aux A hA univ f
  have hu (U : Finset ι) : U \ univ = ∅ := by ext; simp
  simpa only [hu,empty_union,card_univ,powerset_univ,
    abs_of_nonneg (e396_box_form_nonneg A hA _)] using h

end
end

           
section
open Finset Function
open scoped BigOperators

section

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_fejer (H : ℕ) (f : Finset ι → ℤ → ℝ) (n : ℤ) : ℝ :=
  𝔼 x : ι → Ico (0:ℤ) H, 𝔼 y : ι → Ico (0:ℤ) H, ∏ T,
    f T (n + ∑ i, (e396_box_corner x y T i).val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_fejer_root (H : ℕ) (f : Finset ι → ℤ → ℝ) (n : ℤ) : ℝ :=
  𝔼 x : ι → Ico (0:ℤ) H, 𝔼 y : ι → Ico (0:ℤ) H, ∏ T,
    f T (n + ∑ i ∈ T, ((y i).val - (x i).val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_fin_Ico (H : ℕ) : Fin H ≃ Ico (0:ℤ) H where
  toFun x := ⟨x.val,mem_Ico.mpr ⟨by positivity,by exact_mod_cast x.isLt⟩⟩
  invFun x := ⟨x.val.toNat,by have := mem_Ico.mp x.property; omega⟩
  left_inv x := Fin.ext (by simp)
  right_inv x := Subtype.ext (Int.toNat_of_nonneg (mem_Ico.mp x.property).1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_fin (H : ℕ) (f : Finset ι → ℤ → ℝ) (n : ℤ) :
    e396_fejer ι H f n =
      𝔼 x : ι → Fin H, 𝔼 y : ι → Fin H, ∏ T,
        f T (n + ∑ i, ((e396_box_corner x y T i).val:ℤ)) := by
  symm
  apply Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl ι) (e396_fin_Ico H))
  intro x
  apply Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl ι) (e396_fin_Ico H))
  intro y
  apply Finset.prod_congr rfl
  intro T _
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> simp [e396_box_corner,hi,e396_fin_Ico]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_bound {H : ℕ} (hH : 0 < H) (f : Finset ι → ℤ → ℝ)
    (hf : ∀ T z, |f T z| ≤ 1) (n : ℤ) : |e396_fejer ι H f n| ≤ 1 := by
  have : Nonempty (Ico (0:ℤ) H) := ⟨⟨0,by simp [hH]⟩⟩
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro x _
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro y _
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun T _ => hf T _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_nonneg [Nonempty ι] {H : ℕ} (hH : 0 < H)
    (f : ℤ → ℝ) (n : ℤ) : 0 ≤ e396_fejer ι H (fun _ => f) n := by
  have : Nonempty (Ico (0:ℤ) H) := ⟨⟨0,by simp [hH]⟩⟩
  let A : (ℤ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj n
  exact e396_box_form_nonneg A (fun _ _ h => h n)
    (fun z (x : ι → Ico (0:ℤ) H) => f (z + ∑ i, (x i).val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_gcs [Nonempty ι] {H : ℕ} (hH : 0 < H)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (f : Finset ι → ℤ → ℝ) :
    |A (e396_fejer ι H f)| ^ (2 ^ Fintype.card ι) ≤
      ∏ T, A (e396_fejer ι H (fun _ => f T)) := by
  have : Nonempty (Ico (0:ℤ) H) := ⟨⟨0,by simp [hH]⟩⟩
  exact e396_box_gcs A hA
    (fun n T (x : ι → Ico (0:ℤ) H) => f T (n + ∑ i, (x i).val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_root_dual (H : ℕ) (f : Finset ι → ℤ → ℝ) (n : ℤ) :
    e396_fejer_root ι H f n = f ∅ n * 𝔼 x : ι → Ico (0:ℤ) H,
      e396_interval_dual univ H (fun T z => f T (z - ∑ i ∈ T, (x i).val)) n := by
  unfold e396_fejer_root e396_interval_dual
  simp only [Finset.mul_expect,powerset_univ]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  rw [← Finset.mul_prod_erase _ _ (mem_univ (∅ : Finset ι))]
  simp only [sum_empty,sub_zero,add_zero,sum_sub_distrib,add_sub_assoc]

end
end

               
section
open Finset Function
open scoped BigOperators

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H h : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_slide_one (hH : 0 < H) (hh : 0 < h)
    (F : (ι → ℤ) → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    (𝔼 x : ι → Ico (0:ℤ) H, F (fun i => (x i).val)) ≤
      (𝔼 x : ι → Ico (0:ℤ) H, 𝔼 u : ι → Ico (0:ℤ) h,
        F (fun i => (x i).val + (u i).val)) + (Fintype.card ι:ℝ) * (2 * h / H) := by
  have : Nonempty (Ico (0:ℤ) h) := ⟨⟨0,by simp [hh]⟩⟩
  rw [Finset.expect_comm]
  have h₀ (u : ι → Ico (0:ℤ) h) := (abs_le.mp (e396_box_shift H h hH F hF u)).2
  have h₁ := Finset.expect_le univ_nonempty (fun u _ => h₀ u)
  rw [Finset.expect_sub_distrib,Fintype.expect_const] at h₁
  exact sub_le_iff_le_add'.mp h₁

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_slide_pair (hH : 0 < H) (hh : 0 < h)
    (F : (ι → ℤ) → (ι → ℤ) → ℝ) (hF : ∀ x y, |F x y| ≤ 1) :
    (𝔼 x : ι → Ico (0:ℤ) H, 𝔼 y : ι → Ico (0:ℤ) H,
      F (fun i => (x i).val) (fun i => (y i).val)) ≤
    (𝔼 x : ι → Ico (0:ℤ) H, 𝔼 y : ι → Ico (0:ℤ) H,
      𝔼 u : ι → Ico (0:ℤ) h, 𝔼 v : ι → Ico (0:ℤ) h,
        F (fun i => (x i).val + (u i).val) (fun i => (y i).val + (v i).val)) +
      2 * ((Fintype.card ι:ℝ) * (2 * h / H)) := by
  have : Nonempty (Ico (0:ℤ) H) := ⟨⟨0,by simp [hH]⟩⟩
  have : Nonempty (Ico (0:ℤ) h) := ⟨⟨0,by simp [hh]⟩⟩
  let G (x : ι → ℤ) := 𝔼 y : ι → Ico (0:ℤ) H, F x (fun i => (y i).val)
  have hg (x : ι → ℤ) : |G x| ≤ 1 :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hF x _)
  rw [two_mul, ← add_assoc]
  refine (e396_box_slide_one hH hh G hg).trans (add_le_add_left ?_ _)
  rw [← Finset.expect_const (ι := ι → Ico (0:ℤ) H) univ_nonempty
    ((Fintype.card ι:ℝ) * (2 * h / H)), ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  let K (y : ι → ℤ) := 𝔼 u : ι → Ico (0:ℤ) h, F (fun i => (x i).val + (u i).val) y
  have hk (y : ι → ℤ) : |K y| ≤ 1 :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hF _ y)
  have he := e396_box_slide_one hH hh K hk
  unfold G
  rw [Finset.expect_comm]
  refine he.trans_eq ?_
  congr 1
  apply Finset.expect_congr rfl
  intro y _
  exact Finset.expect_comm _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_gcs_uniform [Nonempty ι] (hh : 0 < h)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (f : Finset ι → ℤ → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hu : ∀ T, A (e396_fejer ι h (fun _ => f T)) ≤ M) :
    |A (e396_fejer ι h f)| ≤ M := by
  have hn (T : Finset ι) : 0 ≤ A (e396_fejer ι h (fun _ => f T)) := by
    rw [← map_zero A]
    exact hA fun n => e396_fejer_nonneg ι hh (f T) n
  have h₀ := (e396_fejer_gcs ι hh A hA f).trans
    (Finset.prod_le_prod₀ (fun T _ => hn T) (fun T _ => hu T))
  rw [prod_const,card_univ,Fintype.card_finset] at h₀
  exact le_of_pow_le_pow_left₀ (by positivity) hM h₀

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_translate (f : ℤ → ℝ) (t n : ℤ) :
    e396_fejer ι h (fun _ z => f (z+t)) n =
    e396_fejer ι h (fun _ => f) (n+t) := by
  simp only [e396_fejer,add_right_comm n _ t]

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_shift_mem [Nonempty ι] (x : ι → Ico (0:ℤ) H) :
    (∑ i, (x i).val) ∈ Ico (0:ℤ) (Fintype.card ι * H) := by
  apply mem_Ico.mpr
  refine ⟨sum_nonneg (fun i _ => (mem_Ico.mp (x i).property).1),?_⟩
  have ht := Finset.sum_lt_sum_of_nonempty univ_nonempty
    (fun i _ => (mem_Ico.mp (x i).property).2)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_corner_add {X Y : Type*} (x y : ι → X) (u v : ι → Y)
    (F : X → ℤ) (G : Y → ℤ) (T : Finset ι) :
    (∑ i, e396_box_corner (fun i => F (x i)+G (u i)) (fun i => F (y i)+G (v i)) T i) =
      (∑ i, F (e396_box_corner x y T i)) + ∑ i, G (e396_box_corner u v T i) := by
  rw [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> simp [e396_box_corner,hi]

                                                                         
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_mono (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hH : 0 < H) (hh : 0 < h)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (h1 : A 1 = 1)
    (f : ℤ → ℝ) (hf : ∀ z, |f z| ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (hs : ∀ t ∈ Ico (0:ℤ) (Fintype.card ι * H), ∀ g : ℤ → ℝ, (∀ n, |g n| ≤ 1) →
      |A (fun n => g (n+t)) - A g| ≤ η) :
    A (e396_fejer ι H (fun _ => f)) ≤ A (e396_fejer ι h (fun _ => f)) +
      η + 2 * ((Fintype.card ι:ℝ) * (2 * h / H)) := by
  have : Nonempty (Ico (0:ℤ) H) := ⟨⟨0,by simp [hH]⟩⟩
  let F (x y : ι → ℤ) := A (fun n => ∏ T, f (n + ∑ i, e396_box_corner x y T i))
  have hb (x y : ι → ℤ) : |F x y| ≤ 1 := by
    refine (e396_linear_abs A hA _).trans (le_trans ?_ h1.le)
    apply hA
    intro n
    dsimp only
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hf _
  have hu : A (e396_fejer ι H (fun _ => f)) =
      𝔼 x : ι → Ico (0:ℤ) H, 𝔼 y : ι → Ico (0:ℤ) H,
        F (fun i => (x i).val) (fun i => (y i).val) := by
    unfold e396_fejer
    simp only [e396_map_expect]
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro y _
    have he (T : Finset ι) (i : ι) : (e396_box_corner x y T i).val =
        e396_box_corner (fun i => (x i).val) (fun i => (y i).val) T i := by
      by_cases hi : i ∈ T <;> simp [e396_box_corner,hi]
    simp only [he,F]
  rw [hu]
  refine (e396_box_slide_pair hH hh F hb).trans (add_le_add_left ?_ _)
  apply Finset.expect_le univ_nonempty
  intro x _
  apply Finset.expect_le univ_nonempty
  intro y _
  let t (T : Finset ι) := ∑ i, (e396_box_corner x y T i).val
  let g (T : Finset ι) (z : ℤ) := f (z + t T)
  have he (u v : ι → Ico (0:ℤ) h) :
      F (fun i => (x i).val + (u i).val) (fun i => (y i).val + (v i).val) =
        A (fun n => ∏ T, g T (n + ∑ i, (e396_box_corner u v T i).val)) := by
    unfold F
    congr 1
    funext n
    apply Finset.prod_congr rfl
    intro T _
    rw [e396_fejer_corner_add x y u v Subtype.val Subtype.val T]
    unfold g t
    congr 1
    ring
  have he' : (𝔼 u : ι → Ico (0:ℤ) h, 𝔼 v : ι → Ico (0:ℤ) h,
      F (fun i => (x i).val + (u i).val) (fun i => (y i).val + (v i).val)) =
      A (e396_fejer ι h g) := by
    unfold e396_fejer
    simp only [he,e396_map_expect]
  rw [he']
  refine (le_abs_self _).trans (e396_fejer_gcs_uniform hh A hA g _ ?_ ?_)
  · refine add_nonneg ?_ hη
    rw [← map_zero A]
    exact hA fun n => e396_fejer_nonneg ι hh f n
  · intro T
    have hv := (abs_le.mp (hs (t T) (e396_fejer_shift_mem _) _
      (e396_fejer_bound ι hh (fun _ => f) (fun _ => hf)))).2
    have hw : e396_fejer ι h (fun _ => g T) =
        fun n => e396_fejer ι h (fun _ => f) (n + t T) := by
      funext n
      exact e396_fejer_translate _ _ _
    rw [hw]
    exact sub_le_iff_le_add'.mp hv

end
end

                   
section
open Finset Function
open scoped BigOperators

section

variable {ι Ω α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    [Nontrivial ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_mask_one (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (f : Ω → (ι → α) → ℝ) (j : ι) (m : α → ℝ) (hm : ∀ a, |m a| ≤ 1) :
    e396_box_form A (fun ω _ x => f ω x * m (x j)) ≤
      e396_box_form A (fun ω _ => f ω) := by
  obtain ⟨i,hi⟩ := exists_ne j
  rw [e396_box_split A i, e396_box_split A i]
  change A _ ≤ A _
  apply hA
  intro ω
  apply Finset.expect_le_expect
  intro x _
  apply Finset.expect_le_expect
  intro y _
  let M := ∏ T ∈ (univ.erase i).powerset, m (e396_box_corner x y T j)
  have hM : |M| ≤ 1 := by
    unfold M
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hm _
  have he : e396_box_side i (fun ω _ x => f ω x * m (x j)) ω x y =
      e396_box_side i (fun ω _ => f ω) ω x y * M := by
    simp only [e396_box_side, prod_mul_distrib, Function.update_of_ne (Ne.symm hi),
      Finset.expect_mul, M]
  simp only [Pi.mul_apply,he,← sq,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((sq_abs M).ge.trans (pow_le_one₀ (abs_nonneg _) hM))

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_mask (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (f : Ω → (ι → α) → ℝ) (S : Finset ι) (m : ι → α → ℝ) (hm : ∀ i a, |m i a| ≤ 1) :
    e396_box_form A (fun ω _ x => f ω x * ∏ j ∈ S, m j (x j)) ≤
      e396_box_form A (fun ω _ => f ω) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have h := e396_box_mask_one A hA (fun ω x => f ω x * ∏ i ∈ S, m i (x i)) j (m j) (hm j)
    simpa only [prod_insert hj,mul_assoc,mul_comm,mul_left_comm] using h.trans ih

                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_restrict {β : Type*} [Fintype β] [Nonempty β]
    (A : (Ω → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (f : Ω → (ι → α) → ℝ) (e : β → α) (he : Injective e) :
    ((Fintype.card β : ℝ) / Fintype.card α) ^ (2 * Fintype.card ι) *
      e396_box_form A (fun ω _ (x : ι → β) => f ω (e ∘ x)) ≤
      e396_box_form A (fun ω _ => f ω) := by
  classical
  let m (_ : ι) (a : α) := if a ∈ Set.range e then (1:ℝ) else 0
  have hm (i : ι) (a : α) : |m i a| ≤ 1 := by unfold m; split <;> norm_num
  let F (ω : Ω) (x : ι → α) := f ω x * ∏ i, m i (x i)
  let E (p : (ι → β) × (ι → β)) := (e ∘ p.1,e ∘ p.2)
  have hE : Injective E := by
    intro u v huv
    exact Prod.ext (funext fun i => he (congrFun (congrArg Prod.fst huv) i))
      (funext fun i => he (congrFun (congrArg Prod.snd huv) i))
  refine le_trans (le_of_eq ?_) (e396_box_mask A hA f univ m hm)
  rw [← smul_eq_mul,e396_box_form,e396_box_form,← map_smul]
  congr 1
  funext ω
  let φ (p : (ι → β) × (ι → β)) :=
    ∏ T, f ω (e ∘ e396_box_corner p.1 p.2 T)
  let ψ (p : (ι → α) × (ι → α)) := ∏ T, F ω (e396_box_corner p.1 p.2 T)
  have hcomp (p : (ι → β) × (ι → β)) : φ p = ψ (E p) := by
    apply Finset.prod_congr rfl
    intro T _
    have hc : e396_box_corner (E p).1 (E p).2 T = e ∘ e396_box_corner p.1 p.2 T := by
      funext i
      by_cases hi : i ∈ T <;> simp [e396_box_corner,E,hi]
    rw [hc]
    simp [F, m]
  have hzero (p : (ι → α) × (ι → α)) (hp : p ∉ Set.range E) : ψ p = 0 := by
    have hex : ∃ T : Finset ι, ∃ i, e396_box_corner p.1 p.2 T i ∉ Set.range e := by
      by_contra! h
      have h₀ (i : ι) : ∃ a, e a = p.1 i := by
        simpa [e396_box_corner,Set.mem_range] using h ∅ i
      have h₁ (i : ι) : ∃ a, e a = p.2 i := by
        simpa [e396_box_corner,Set.mem_range] using h univ i
      choose a ha using h₀
      choose b hb using h₁
      exact hp ⟨(a,b),Prod.ext (funext ha) (funext hb)⟩
    obtain ⟨T,i,hi⟩ := hex
    refine Finset.prod_eq_zero (mem_univ T) ?_
    unfold F
    rw [Finset.prod_eq_zero (mem_univ i) (show m i _ = 0 from ite_eq_right hi),mul_zero]
  have hr := e396_expect_extend E hE φ ψ hzero hcomp
  rw [← Finset.univ_product_univ, ← Finset.univ_product_univ (α := ι → β),
    Finset.expect_product,Finset.expect_product] at hr
  have heq : (Fintype.card ((ι → β) × (ι → β)):ℝ) / Fintype.card ((ι → α) × (ι → α)) =
      ((Fintype.card β:ℝ) / Fintype.card α) ^ (2 * Fintype.card ι) := by
    rw [mul_comm 2,pow_mul,sq]
    simp only [Fintype.card_prod,Fintype.card_fun,Nat.cast_mul,Nat.cast_pow,div_pow,div_mul_div_comm]
  rw [heq] at hr
  exact hr.symm

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_restrict (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {H h : ℕ} (hh : 0 < h) (hle : h ≤ H)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (f : ℤ → ℝ) :
    ((h:ℝ) / H) ^ (2 * Fintype.card ι) * A (e396_fejer ι h (fun _ => f)) ≤
      A (e396_fejer ι H (fun _ => f)) := by
  have hH := hh.trans_le hle
  have : Nonempty (Ico (0:ℤ) H) := ⟨⟨0,by simp [hH]⟩⟩
  have : Nonempty (Ico (0:ℤ) h) := ⟨⟨0,by simp [hh]⟩⟩
  let e (x : Ico (0:ℤ) h) : Ico (0:ℤ) H :=
    ⟨x.val, Ico_subset_Ico le_rfl (by exact_mod_cast hle) x.property⟩
  have he : Injective e := fun _ _ he =>
    Subtype.ext (congrArg (fun z : Ico (0:ℤ) H => z.val) he)
  have hc := e396_box_restrict A hA (fun n (x : ι → Ico (0:ℤ) H) =>
    f (n + ∑ i, (x i).val)) e he
  simp only [Fintype.card_coe,Int.card_Ico,sub_zero,Int.toNat_natCast] at hc
  exact hc
end

               
section
open Finset Function
open scoped BigOperators

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {h : ℕ}

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_fejer_test (s : Finset ι) (L c : ℕ) (g : Finset ι → ℤ → ℝ)
    (n : ℤ) (x : ι → Ico (0:ℤ) h) : ℝ :=
  𝔼 y : ι → Ico (0:ℤ) L, ∏ T ∈ s.powerset.erase ∅,
    g T (c * (n + ∑ i ∈ Tᶜ, (x i).val) + ∑ i ∈ T, ((y i).val + c * (h:ℤ)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_test_shift (s : Finset ι) (L c : ℕ) (hL : 0 < L)
    (g : Finset ι → ℤ → ℝ) (hg : ∀ T ∈ s.powerset.erase ∅, ∀ z, |g T z| ≤ 1)
    (n : ℤ) (x : ι → Ico (0:ℤ) h) :
    |e396_interval_dual s L g (c * (n + ∑ i, (x i).val)) - e396_fejer_test s L c g n x| ≤
      (Fintype.card ι : ℝ) * (2 * ((c:ℝ) * h + 1) / L) := by
  let F (y : ι → ℤ) := ∏ T ∈ s.powerset.erase ∅,
    g T (c * (n + ∑ i, (x i).val) + ∑ i ∈ T, y i)
  have hf (y : ι → ℤ) : |F y| ≤ 1 := by
    unfold F
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun T hT => hg T hT _
  let r (i : ι) : Ico (0:ℤ) ((c*h+1:ℕ):ℤ) := ⟨c * ((h:ℤ) - (x i).val),by
    obtain ⟨hi,hj⟩ := mem_Ico.mp (x i).property
    rw [mem_Ico]
    push_cast
    exact ⟨mul_nonneg (by positivity) (by omega),
      (mul_le_mul_of_nonneg_left (sub_le_self _ hi) (Nat.cast_nonneg c)).trans_lt (by omega)⟩⟩
  have he : (𝔼 y : ι → Ico (0:ℤ) L, F (fun i => (y i).val + (r i).val)) =
      e396_fejer_test s L c g n x := by
    apply Finset.expect_congr rfl
    intro y _
    apply Finset.prod_congr rfl
    intro T _
    congr 1
    dsimp only [r]
    rw [← Finset.sum_add_sum_compl T (fun i => (x i).val),sum_add_distrib,
      ← Finset.mul_sum,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
    ring
  have hs := e396_box_shift L (c*h+1) hL F hf r
  rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hs
  exact hs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_test_bound (s : Finset ι) (L c : ℕ) (hL : 0 < L)
    (g : Finset ι → ℤ → ℝ) (hg : ∀ T ∈ s.powerset.erase ∅, ∀ z, |g T z| ≤ 1)
    (n : ℤ) (x : ι → Ico (0:ℤ) h) :
    |e396_fejer_test s L c g n x| ≤ 1 := by
  have : Nonempty (Ico (0:ℤ) L) := ⟨⟨0,by simp [hL]⟩⟩
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro y _
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun T hT => hg T hT _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_test_product [Nonempty ι] (hh : 0 < h) (s : κ → Finset ι)
    (L c : κ → ℕ) (hL : ∀ j, 0 < L j) (f : ℤ → ℝ)
    (g : κ → Finset ι → ℤ → ℝ)
    (hg : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g j T z| ≤ 1) (n : ℤ) :
    |𝔼 x : ι → Ico (0:ℤ) h, f (n + ∑ i, (x i).val) *
      ∏ j, e396_fejer_test (s j) (L j) (c j) (g j) n x| ^ (2 ^ Fintype.card ι) ≤
        e396_fejer ι h (fun _ => f) n := by
  classical
  have : Nonempty (Ico (0:ℤ) h) := ⟨⟨0,by simp [hh]⟩⟩
  let R (j : κ) := ι → Ico (0:ℤ) (L j)
  have : ∀ j, Nonempty (R j) := fun j => ⟨fun _ => ⟨0,by simp [hL j]⟩⟩
  let D := univ.sigma (fun j => (s j).powerset.erase ∅)
  let F (_ : ∀ j, R j) (x : ι → Ico (0:ℤ) h) := f (n + ∑ i, (x i).val)
  let G (y : ∀ j, R j) (p : Σ _ : κ, Finset ι) (x : ι → Ico (0:ℤ) h) :=
    g p.1 p.2 (c p.1 * (n + ∑ i ∈ p.2ᶜ, (x i).val) +
      ∑ i ∈ p.2, ((y p.1 i).val + c p.1 * (h:ℤ)))
  have hb (y : ∀ j, R j) (p) (hp : p ∈ D) (x) : |G y p x| ≤ 1 :=
    hg p.1 p.2 (mem_sigma.mp hp).2 _
  have ho (y : ∀ j, R j) (p) (hp : p ∈ D) :
      ∃ i ∈ univ, ∀ x t, G y p (update x i t) = G y p x := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_sigma.mp hp).2).1
    refine ⟨i,mem_univ _,?_⟩
    intro x t
    have hu : (∑ j ∈ p.2ᶜ, (update x i t j).val) = ∑ j ∈ p.2ᶜ, (x j).val := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by
        intro he
        exact (mem_compl.mp hj) (he.symm ▸ hi))]
    simp only [G,hu]
  have hc := e396_box_cs_family univ_nonempty D F G hb ho
  have he : (𝔼 y, 𝔼 x, F y x * ∏ p ∈ D, G y p x) =
      𝔼 x : ι → Ico (0:ℤ) h, f (n + ∑ i, (x i).val) *
        ∏ j, e396_fejer_test (s j) (L j) (c j) (g j) n x := by
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro x _
    unfold e396_fejer_test
    rw [e396_prod_expect_pi,mul_expect]
    apply Finset.expect_congr rfl
    intro y _
    unfold D
    rw [Finset.prod_sigma]
  rw [he] at hc
  simpa only [F,card_univ,powerset_univ,Fintype.expect_const,e396_fejer] using hc

end
end

                  
section
open Finset Function
open scoped BigOperators

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] {h H : ℕ}

                                                                       
                                                                         
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_dual_estimate (hh : 0 < h) (s : κ → Finset ι)
    (L c : κ → ℕ) (hL : ∀ j, 0 < L j) (f : ℤ → ℝ)
    (g : κ → Finset ι → ℤ → ℝ)
    (hg : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g j T z| ≤ 1)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (h1 : A 1 = 1)
    (η M : ℝ)
    (hm : ∀ t ∈ Ico (0:ℤ) (Fintype.card ι * h), A (fun n => |f (n+t)|) ≤ M)
    (hs : ∀ t ∈ Ico (0:ℤ) (Fintype.card ι * h),
      |A (fun n => f (n+t) * ∏ j, e396_interval_dual (s j) (L j) (g j) (c j * (n+t))) -
       A (fun n => f n * ∏ j, e396_interval_dual (s j) (L j) (g j) (c j * n))| ≤ η) :
    let δ := ∑ j, (Fintype.card ι:ℝ) * (2 * ((c j:ℝ) * h + 1) / L j)
    (max 0 (|A (fun n => f n * ∏ j, e396_interval_dual (s j) (L j) (g j) (c j * n))| -
      η - δ * M)) ^ (2 ^ Fintype.card ι) ≤ A (e396_fejer ι h (fun _ => f)) := by
  intro δ
  have : Nonempty (Ico (0:ℤ) h) := ⟨⟨0,by simp [hh]⟩⟩
  have hd : 0 ≤ δ := Finset.sum_nonneg fun _ _ => by positivity
  let Z (n : ℤ) := f n * ∏ j, e396_interval_dual (s j) (L j) (g j) (c j * n)
  let t (x : ι → Ico (0:ℤ) h) := ∑ i, (x i).val
  let V (x : ι → Ico (0:ℤ) h) (n : ℤ) :=
    f (n + t x) * ∏ j, e396_fejer_test (s j) (L j) (c j) (g j) n x
  have hp (x : ι → Ico (0:ℤ) h) (n : ℤ) :
      |Z (n+t x) - V x n| ≤ δ * |f (n+t x)| := by
    unfold Z V
    rw [← mul_sub,abs_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (e396_prod_diff univ _ _
      (fun j => e396_interval_dual_bound (s j) (L j) (hL j) (g j) (hg j) _)
      (fun j => e396_fejer_test_bound (s j) (L j) (c j) (hL j) (g j) (hg j) n x)).trans ?_
    exact Finset.sum_le_sum fun j _ =>
      e396_fejer_test_shift (s j) (L j) (c j) (hL j) (g j) (hg j) n x
  let W (n : ℤ) := 𝔼 x, V x n
  have he (x : ι → Ico (0:ℤ) h) : |A Z - A (V x)| ≤ η + δ * M := by
    have ht := e396_fejer_shift_mem x
    have hu := hs _ ht
    rw [abs_sub_comm] at hu
    refine (abs_sub_le (A Z) (A (fun n => Z (n+t x))) (A (V x))).trans (add_le_add hu ?_)
    rw [← map_sub]
    refine (e396_linear_abs A hA _).trans ?_
    have hb : (fun n => |((fun n => Z (n+t x)) - V x) n|) ≤
        δ • (fun n => |f (n+t x)|) := hp x
    refine (hA hb).trans ?_
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hm _ ht) hd
  have ha : |A Z - A W| ≤ η + δ * M := by
    unfold W
    rw [e396_map_expect]
    exact e396_expect_dist_const _ _ _ he
  have hb : max 0 (|A Z| - η - δ * M) ≤ |A W| := by
    refine max_le (abs_nonneg _) ?_
    have ht := abs_sub_le (A Z) (A W) 0
    rw [sub_zero,sub_zero] at ht
    linarith
  refine (pow_le_pow_left₀ (le_max_left 0 _) hb _).trans ?_
  rw [e396_abs_pow_two _ _ Fintype.card_ne_zero]
  refine (e396_linear_pow_two A hA h1 W _).trans ?_
  apply hA
  intro n
  change W n ^ (2 ^ Fintype.card ι) ≤ _
  rw [← e396_abs_pow_two _ _ Fintype.card_ne_zero]
  exact e396_fejer_test_product hh s L c hL f g hg n

end
end

             
section
open scoped BigOperators
open Finset
noncomputable section

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_trans_avg {G : Type*} [Fintype G] [AddCommGroup G] (g : G) (f : G → ℝ) :
    (𝔼 x, f (x + g)) = 𝔼 x, f x :=
  Fintype.expect_bijective (Equiv.addRight g) (Equiv.addRight g).bijective _ _ (fun _ => rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_abs_expect {G : Type*} [Fintype G] (f : G → ℝ) :
    |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, abs_div, abs_of_nonneg (show (0:ℝ) ≤ ((univ : Finset G).card : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N q : ℕ} [NeZero N] [NeZero q]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_red (q : ℕ) (x : ι → ZMod N) : ι → ZMod q := fun i => (x i).val

                                                                       
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_box_error (f : (ι → ZMod q) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    |(𝔼 x : ι → ZMod N, f (e396_red q x)) - (𝔼 y, f y)| ≤
      (Fintype.card ι : ℝ) * (q:ℝ) / N := by
  let c (y : ι → ZMod q) : ι → ZMod N := fun i => (y i).val
  let H (x : ι → ZMod N) : ℝ := ∑ i, ((x i).val : ℝ)
  let A (y : ι → ZMod q) (x : ι → ZMod N) :=
    f (e396_red q (x + c y)) - f (e396_red q x + y)
  have he : (𝔼 x : ι → ZMod N, f (e396_red q x)) - (𝔼 y, f y) = 𝔼 y, 𝔼 x, A y x := by
    unfold A
    simp only [expect_sub_distrib]
    congr 1
    · symm
      exact (expect_congr rfl (fun y _ => e396_trans_avg (c y) (fun x => f (e396_red q x)))).trans
        (Fintype.expect_const _)
    · rw [expect_comm]
      symm
      exact (expect_congr rfl (fun x _ => by
        simp_rw [add_comm (e396_red q x)]
        exact e396_trans_avg (e396_red q x) f)).trans (Fintype.expect_const _)
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have aux (y : ι → ZMod q) (x : ι → ZMod N) :
      |A y x| ≤ (H x - H (x + c y) + (Fintype.card ι : ℝ) * q) / N := by
    let B (i : ι) := ((x i).val : ℝ) - ((x i + c y i).val : ℝ) + q
    have hu : H x - H (x + c y) + (Fintype.card ι : ℝ) * q = ∑ i, B i := by
      simp [B, H, sum_add_distrib, sum_sub_distrib]
    have hb (i : ι) : 0 ≤ B i := by
      have h := Nat.mod_le ((x i).val + (y i).val) N
      have hy := (y i).val_lt
      dsimp [B, c]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      rw [sub_add_eq_add_sub, sub_nonneg]
      exact_mod_cast h.trans (Nat.add_le_add_left hy.le _)
    rw [hu, le_div_iff₀ hN]
    by_cases hw : ∀ i, (x i).val + (y i).val < N
    · have hxy : e396_red q (x + c y) = e396_red q x + y := by
        funext i
        simp only [e396_red, Pi.add_apply, c, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod,
          Nat.mod_eq_of_lt (hw i), Nat.cast_add, ZMod.natCast_zmod_val]
      simpa only [A, hxy, sub_self, abs_zero, zero_mul] using sum_nonneg (s := univ) (fun i _ => hb i)
    push Not at hw
    obtain ⟨i, hi⟩ := hw
    have ha : |A y x| ≤ 1 := by
      let u := e396_red q (x + c y)
      let v := e396_red q x + y
      change |f u - f v| ≤ 1
      rw [abs_le]
      constructor <;> linarith [(hf u).1, (hf u).2, (hf v).1, (hf v).2]
    refine (mul_le_of_le_one_left hN.le ha).trans (le_trans ?_
      (single_le_sum (f := B) (fun j _ => hb j) (mem_univ i)))
    dsimp [B, c]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, sub_add_eq_add_sub, le_sub_iff_add_le]
    have h := Nat.mod_add_div ((x i).val + (y i).val) N
    have h1 : 1 ≤ ((x i).val + (y i).val) / N := Nat.div_pos hi (NeZero.pos _)
    have h2 := Nat.mul_le_mul_left N h1
    have h3 := (y i).val_lt
    exact_mod_cast (show N + ((x i).val + (y i).val) % N ≤ (x i).val + q by omega)
  rw [he]
  refine (e396_abs_expect _).trans ?_
  apply Finset.expect_le univ_nonempty
  intro y _
  refine (e396_abs_expect _).trans ((expect_le_expect (s := univ) (fun x _ => aux y x)).trans ?_)
  rw [← expect_div, expect_add_distrib, expect_sub_distrib, e396_trans_avg, Fintype.expect_const]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_form (b : Finset ι → ℤ) (x : Option ι → ZMod q) (T : Finset ι) : ZMod q :=
  x none + (∑ i ∈ T, x (some i)) + b T

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_hit (b : Finset ι → ℤ) (x : Option ι → ZMod q) : ℝ :=
  if (∏ T : Finset ι, e396_form b x T) = 0 then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_bad (b : Finset ι → ℤ) (p : ℕ) (x : Option ι → ZMod N) : ℝ :=
  if hp : p ≠ 0 then
    letI : NeZero p := ⟨hp⟩
    e396_hit b (e396_red p x)
  else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_density (b : Finset ι → ℤ) (p : ℕ) : ℝ :=
  if hp : p ≠ 0 then
    letI : NeZero p := ⟨hp⟩
    𝔼 x : Option ι → ZMod p, e396_hit b x
  else 0

omit [DecidableEq ι] [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_bad_eq (b : Finset ι → ℤ) (x : Option ι → ZMod N) :
    e396_bad b q x = e396_hit b (e396_red q x) := dite_eq_left (NeZero.ne _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_density_eq (b : Finset ι → ℤ) :
    e396_density b q = 𝔼 x : Option ι → ZMod q, e396_hit b x := dite_eq_left (NeZero.ne _)

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_hit_map (b : Finset ι → ℤ) {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (x : Option ι → ZMod (m*n)) :
    e396_hit b x = e396_hit b (fun i => (ZMod.chineseRemainder h (x i)).1) *
      e396_hit b (fun i => (ZMod.chineseRemainder h (x i)).2) := by
  let e := ZMod.chineseRemainder h
  have hh (A : ZMod (m*n)) : A = 0 ↔ (e A).1 = 0 ∧ (e A).2 = 0 := by
    rw [← e.injective.eq_iff, map_zero]
    exact Prod.ext_iff
  unfold e396_hit
  simp only [hh]
  simp only [e396_form, map_prod, map_add, map_sum, map_intCast, Prod.fst_prod, Prod.snd_prod,
    Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.fst_intCast, Prod.snd_intCast, e]
  split_ifs <;> simp_all

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_density_mul (b : Finset ι → ℤ) {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) :
    e396_density b (m*n) = e396_density b m * e396_density b n := by
  let e : (Option ι → ZMod (m*n)) ≃ (Option ι → ZMod m) × (Option ι → ZMod n) :=
    (Equiv.piCongrRight fun _ => (ZMod.chineseRemainder h).toEquiv).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  have he := Fintype.expect_bijective e e.bijective (e396_hit b)
    (fun z => e396_hit b z.1 * e396_hit b z.2) (fun x => e396_hit_map b h x)
  rw [← univ_product_univ, expect_product] at he
  simp only [e396_density_eq, he, ← mul_expect, ← expect_mul]

omit [DecidableEq ι] [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_bad_mul (b : Finset ι → ℤ) {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (x : Option ι → ZMod N) :
    e396_bad b (m*n) x = e396_bad b m x * e396_bad b n x := by
  rw [e396_bad_eq, e396_hit_map b h]
  simp only [e396_red, map_natCast, Prod.fst_natCast, Prod.snd_natCast, e396_bad_eq]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_crt_expansion (b : Finset ι → ℤ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    |(𝔼 x : Option ι → ZMod N, ∏ p ∈ S, e396_bad b p x) - ∏ p ∈ S, e396_density b p| ≤
      (Fintype.card (Option ι):ℝ) * (↑(∏ p ∈ S, p) : ℝ) / N := by
  have hh : ∀ U : Finset ℕ, (∀ p ∈ U, Nat.Prime p) →
      (∀ x : Option ι → ZMod N, (∏ p ∈ U, e396_bad b p x) = e396_bad b (∏ p ∈ U, p) x) ∧
      (∏ p ∈ U, e396_density b p) = e396_density b (∏ p ∈ U, p) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      simp [e396_density_eq, e396_bad_eq, e396_hit]
      exact ⟨fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    | @insert p U hp ih =>
      intro h
      have hU : ∀ l ∈ U, Nat.Prime l := fun l hl => h l (mem_insert_of_mem hl)
      have hP := h p (mem_insert_self _ _)
      have : NeZero p := ⟨hP.ne_zero⟩
      have : NeZero (∏ l ∈ U, l) := ⟨(prod_pos fun l hl => (hU l hl).pos).ne'⟩
      have hc : p.Coprime (∏ l ∈ U, l) := Nat.Coprime.prod_right (fun l hl =>
        (Nat.coprime_primes hP (hU l hl)).mpr (by rintro rfl; contradiction))
      simp only [prod_insert hp, (ih hU).1, (ih hU).2, e396_bad_mul b hc, e396_density_mul b hc,
        implies_true, and_self]
  have : NeZero (∏ p ∈ S, p) := ⟨(prod_pos fun p hp => (hS p hp).pos).ne'⟩
  simp only [(hh S hS).1, (hh S hS).2, e396_bad_eq, e396_density_eq]
  exact e396_box_error (e396_hit b) (fun x => by unfold e396_hit; split <;> simp)
end
end

               
section
open scoped BigOperators
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_vanish (b : Finset ι → ℤ) (x : Option ι → ZMod p) (T : Finset ι) : ℝ :=
  if e396_form b x T = 0 then 1 else 0

omit [Fintype ι] [NeZero p] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_translate_form (b : Finset ι → ℤ) (x : Option ι → ZMod p)
    (T : Finset ι) (i : ι) (a : ZMod p) :
    e396_form b (x + Pi.single (some i) a) T =
      e396_form b x T + if i ∈ T then a else 0 := by
  simp [e396_form, sum_add_distrib, Pi.single_apply, add_comm, add_left_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_zero_expect (a : ZMod p) :
    (𝔼 y : ZMod p, if a + y = 0 then (1:ℝ) else 0) = 1 / (p:ℝ) := by
  simp [expect_eq_sum_div_card, add_eq_zero_iff_neg_eq, ZMod.card]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_one_density (b : Finset ι → ℤ) (T : Finset ι) :
    (𝔼 x : Option ι → ZMod p, e396_vanish b x T) = 1 / (p:ℝ) := by
  let f (x : Option ι → ZMod p) := e396_vanish b x T
  have he (y : ZMod p) := e396_trans_avg (Pi.single none y) f
  calc
    _ = 𝔼 y : ZMod p, 𝔼 x : Option ι → ZMod p, f (x + Pi.single none y) := by simp only [he, Fintype.expect_const]; rfl
    _ = _ := by
      rw [expect_comm]
      have h (x : Option ι → ZMod p) (y : ZMod p) :
          e396_form b (x + Pi.single none y) T = e396_form b x T + y := by
        simp [e396_form, add_assoc, add_comm, add_left_comm]
      simp only [f, e396_vanish, h, e396_zero_expect, Fintype.expect_const]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pair_density_aux (b : Finset ι → ℤ) {T U : Finset ι} {i : ι}
    (hi : i ∈ T) (hj : i ∉ U) :
    (𝔼 x : Option ι → ZMod p, e396_vanish b x T * e396_vanish b x U) = 1 / (p:ℝ)^2 := by
  let f (x : Option ι → ZMod p) := e396_vanish b x T * e396_vanish b x U
  have he (y : ZMod p) := e396_trans_avg (Pi.single (some i) y) f
  calc
    _ = 𝔼 y : ZMod p, 𝔼 x : Option ι → ZMod p, f (x + Pi.single (some i) y) := by simp only [he, Fintype.expect_const]; rfl
    _ = _ := by
      rw [expect_comm]
      have h (x : Option ι → ZMod p) (y : ZMod p) :
          f (x + Pi.single (some i) y) =
            (if e396_form b x T + y = 0 then 1 else 0) * e396_vanish b x U := by
        simp [f, e396_vanish, e396_translate_form, hi, hj]
      simp only [h, ← expect_mul, e396_zero_expect, ← mul_expect, e396_one_density]
      ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pair_density (b : Finset ι → ℤ) (T U : Finset ι) (h : T ≠ U) :
    (𝔼 x : Option ι → ZMod p, e396_vanish b x T * e396_vanish b x U) = 1 / (p:ℝ)^2 := by
  by_cases e : T ⊆ U
  · have ne : ¬U ⊆ T := fun ht => h (Subset.antisymm e ht)
    obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp ne
    simp_rw [mul_comm (e396_vanish b _ T)]
    exact e396_pair_density_aux b hi hj
  obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp e
  exact e396_pair_density_aux b hi hj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_count (b : Finset ι → ℤ) (x : Option ι → ZMod p) : ℝ :=
  ∑ T, e396_vanish b x T

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_expect (b : Finset ι → ℤ) :
    (𝔼 x : Option ι → ZMod p, e396_count b x) = 2 ^ Fintype.card ι / (p:ℝ) := by
  simp [e396_count, expect_sum_comm, e396_one_density, Fintype.card_finset, div_eq_mul_inv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_sq (b : Finset ι → ℤ) :
    (𝔼 x : Option ι → ZMod p, (e396_count b x)^2) =
      2 ^ Fintype.card ι / (p:ℝ) + 2 ^ Fintype.card ι * (2 ^ Fintype.card ι - 1) / (p:ℝ)^2 := by
  have h (T U : Finset ι) : (𝔼 x : Option ι → ZMod p, e396_vanish b x T * e396_vanish b x U) =
      1 / (p:ℝ)^2 + if T = U then 1 / (p:ℝ) - 1 / (p:ℝ)^2 else 0 := by
    split
    · subst U
      have hh (x : Option ι → ZMod p) : e396_vanish b x T * e396_vanish b x T = e396_vanish b x T := by
        unfold e396_vanish
        split <;> norm_num
      simp only [hh, e396_one_density]
      ring
    · next ne => simpa using e396_pair_density (p := p) b T U ne
  simp only [e396_count, sq (∑ _ : Finset ι, _), sum_mul, mul_sum, expect_sum_comm, h]
  simp [sum_add_distrib, Fintype.card_finset]
  ring

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_bonferroni (b : Finset ι → ℤ) (p : ℕ) [Fact (Nat.Prime p)]
    (x : Option ι → ZMod p) :
    3 * e396_count b x - (e396_count b x)^2 ≤ 2 * e396_hit b x ∧
      e396_hit b x ≤ e396_count b x := by
  let A := univ.filter (fun T => e396_form b x T = 0)
  have he : e396_count b x = (A.card : ℝ) := by
    simp [e396_count, e396_vanish, A]
  have hi : (∏ T, e396_form b x T) = 0 ↔ 0 < A.card := by
    simp [prod_eq_zero_iff, A, card_pos, Finset.Nonempty]
  simp only [he, e396_hit, hi]
  split
  · next ha =>
      have h1 : (1:ℝ) ≤ A.card := by exact_mod_cast ha
      rcases (show A.card = 1 ∨ 2 ≤ A.card by omega) with hz | hz
      · norm_num [hz]
      · have h2 : (2:ℝ) ≤ A.card := by exact_mod_cast hz
        constructor
        · nlinarith
        · exact h1
  · next ha =>
      simp [show A.card = 0 by omega]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_density_bounds (b : Finset ι → ℤ) (p : ℕ) [Fact (Nat.Prime p)] :
    2 ^ Fintype.card ι / (p:ℝ) - 2 ^ Fintype.card ι * (2 ^ Fintype.card ι - 1) / (2 * (p:ℝ)^2)
      ≤ e396_density b p ∧ e396_density b p ≤ 2 ^ Fintype.card ι / (p:ℝ) := by
  rw [e396_density_eq]
  constructor
  · have h := expect_le_expect (s := univ) (fun x _ => (e396_bonferroni b p x).1)
    rw [expect_sub_distrib, ← mul_expect, ← mul_expect, e396_count_expect, e396_count_sq] at h
    have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
    field_simp at h ⊢
    linarith
  · rw [← e396_count_expect b]
    exact expect_le_expect (fun x _ => (e396_bonferroni b p x).2)
end
end

             
section
open scoped BigOperators
open Finset Function

section

variable {ι G V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]

omit [AddCommGroup G] in
                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_option (f : (Option ι → G) → ℝ) :
    (𝔼 x, f x) = 𝔼 z : G, 𝔼 y : ι → G, f (fun i => Option.elim i z y) := by
  let e := Equiv.piOptionEquivProd (α := ι) (β := fun _ => G)
  have he := Fintype.expect_equiv e.symm (fun p => f (e.symm p)) f (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product] at he
  refine he.symm.trans ?_
  apply Finset.expect_congr rfl
  intro z _
  apply Finset.expect_congr rfl
  intro y _
  congr 1
  funext i
  cases i <;> rfl

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_cube_product (f : G → ℝ) (z : G) (y : ι → G) : ℝ :=
  ∏ T : Finset ι, f (z + ∑ i ∈ T, y i)

                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_full_cube (ι : Type*) [Fintype ι] [DecidableEq ι] (f : G → ℝ) : ℝ :=
  𝔼 x : Option ι → G, ∏ T : Finset ι, f (x none + ∑ i ∈ T, x (some i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_full_cube_eval (f : G → ℝ) :
    e396_full_cube ι f = 𝔼 z, 𝔼 y : ι → G, e396_cube_product f z y := by
  unfold e396_full_cube
  rw [e396_expect_option]
  rfl

omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_product_option (f : G → ℝ) (z t : G) (y : ι → G) :
    e396_cube_product f z (fun i => Option.elim i t y) =
      e396_cube_product f z y * e396_cube_product f (z + t) y := by
  have he : (univ : Finset (Option ι)) = insert none (univ.image some) := by
    ext i
    cases i <;> simp
  have hn : ∀ T : Finset ι, (none : Option ι) ∉ T.image some := by simp
  have hi : Injective (@some ι) := fun _ _ h => Option.some.inj h
  unfold e396_cube_product
  rw [← Finset.powerset_univ (α := Option ι), he, prod_powerset_insert (hn univ),
    powerset_image, prod_image (Finset.image_injective hi).injOn,
    prod_image (Finset.image_injective hi).injOn, powerset_univ]
  simp only [sum_insert (hn _), sum_image hi.injOn, Option.elim_none, Option.elim_some,
    (add_assoc)]

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_full_cube_succ (f : G → ℝ) :
    e396_full_cube (Option ι) f =
      𝔼 y : ι → G, (𝔼 z, e396_cube_product f z y) ^ 2 := by
  rw [e396_full_cube_eval]
  have h : ∀ z, (𝔼 y : Option ι → G, e396_cube_product f z y) =
      𝔼 t, 𝔼 y : ι → G, e396_cube_product f z y * e396_cube_product f (z+t) y := by
    intro z
    rw [e396_expect_option]
    simp only [e396_cube_product_option]
  simp only [h]
  rw [show (𝔼 z, 𝔼 t, 𝔼 y : ι → G,
      e396_cube_product f z y * e396_cube_product f (z+t) y) =
      𝔼 z, 𝔼 y : ι → G, 𝔼 t,
        e396_cube_product f z y * e396_cube_product f (z+t) y from
    Finset.expect_congr rfl (fun _ _ => Finset.expect_comm _ _ _), Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  rw [sq, Fintype.expect_mul_expect]
  apply Finset.expect_congr rfl
  intro z _
  exact Fintype.expect_equiv (Equiv.addLeft z) _ _ (fun _ => rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_full_cube_nonneg (f : G → ℝ) :
    0 ≤ e396_full_cube (Option ι) f := by
  rw [e396_full_cube_succ]
  exact Finset.expect_nonneg (fun _ _ => sq_nonneg _)

                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_directional_cs (v : ι → G →+ V) (f : V → ℝ) (g : ι → V → ℝ)
    (hg : ∀ i z, |g i z| ≤ 1) (ho : ∀ i z t, g i (z + v i t) = g i z) :
    |𝔼 z, f z * ∏ i, g i z| ^ (2 ^ Fintype.card ι) ≤
      |𝔼 z, 𝔼 t : ι → G, ∏ T : Finset ι, f (z + ∑ i ∈ T, v i (t i))| := by
  by_cases h : (univ : Finset ι).Nonempty
  · have hb := e396_von_neumann (AddMonoidHom.id V) (fun z => ⟨z, rfl⟩)
      (fun i a => v i a) h univ f g (fun i _ => hg i) (fun i _ => ⟨i, mem_univ _, ho i⟩)
    simp only [AddMonoidHom.id_apply, card_univ] at hb
    rw [e396_dual_pair (fun i a => v i a) univ (fun _ => f)] at hb
    refine hb.trans (le_trans (le_of_eq ?_) (le_abs_self _))
    rw [powerset_univ]
    apply Finset.expect_congr rfl
    intro z _
    have he : ∀ x : ι → G, (𝔼 y : ι → G, ∏ T : Finset ι,
        f (z + ∑ i ∈ T, (v i (y i) - v i (x i)))) =
        𝔼 t : ι → G, ∏ T : Finset ι, f (z + ∑ i ∈ T, v i (t i)) := by
      intro x
      apply Fintype.expect_equiv (Equiv.subRight x)
      intro y
      simp only [← map_sub]
      rfl
    simp only [he, Fintype.expect_const]
  · have he : (univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [← card_univ, ← powerset_univ, he]
    simp

                                                                                 
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_two_row_cs (v : ι → G ≃+ G) (f w : G → ℝ) (g : ι → G × G → ℝ)
    (hg : ∀ i z, |g i z| ≤ 1) (ho : ∀ i z t, g i (z + (t, v i t)) = g i z) :
    |𝔼 u, 𝔼 d, (f u * w d) * ∏ i, g i (u, d)| ^ (2 ^ (Fintype.card ι + 1)) ≤
      e396_full_cube (Option ι) f * e396_full_cube (Option ι) w := by
  let V (i : ι) := (AddMonoidHom.id G).prod (v i).toAddMonoidHom
  let F (z : G × G) := f z.1 * w z.2
  let A (t : ι → G) := 𝔼 u, e396_cube_product f u t
  let B (t : ι → G) := 𝔼 d, e396_cube_product w d t
  let e : (ι → G) ≃ (ι → G) := Equiv.piCongrRight (fun i => (v i).toEquiv)
  have he : (𝔼 z : G × G, 𝔼 t : ι → G,
      ∏ T : Finset ι, F (z + ∑ i ∈ T, V i (t i))) =
      𝔼 t, A t * B (e t) := by
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro t _
    rw [← Finset.univ_product_univ, Finset.expect_product]
    unfold A B
    rw [Fintype.expect_mul_expect]
    apply Finset.expect_congr rfl
    intro u _
    apply Finset.expect_congr rfl
    intro d _
    simp only [F, e396_cube_product, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
      Finset.prod_mul_distrib]
    rfl
  have h := e396_directional_cs V F g hg ho
  rw [he, ← Finset.univ_product_univ, Finset.expect_product] at h
  rw [pow_succ (2 : ℕ) (Fintype.card ι), pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h 2).trans ?_
  rw [sq_abs, e396_full_cube_succ, e396_full_cube_succ]
  have hB : (𝔼 t, B (e t) ^ 2) = 𝔼 t, B t ^ 2 :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq univ A (fun t => B (e t))
  rw [hB] at hcs
  exact hcs

                                                                          
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_cs {K : Type*} [Field K] [Fintype K]
    (a : K) (b : ι → K) (ha : ∀ i, a ≠ b i)
    (f w : K → ℝ) (g : ι → K → ℝ) (hg : ∀ i z, |g i z| ≤ 1) :
    |𝔼 n, 𝔼 d, w d * (f (n + a * d) * ∏ i, g i (n + b i * d))| ^
       (2 ^ (Fintype.card ι + 1)) ≤
      e396_full_cube (Option ι) f * e396_full_cube (Option ι) w := by
  let v (i : ι) : K ≃+ K := {
    toFun := fun t => t / (a - b i)
    invFun := fun r => r * (a - b i)
    left_inv := fun _ => div_mul_cancel₀ _ (sub_ne_zero.mpr (ha i))
    right_inv := fun _ => mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ha i))
    map_add' := fun _ _ => add_div _ _ _
  }
  let H (i : ι) (z : K × K) := g i (z.1 + (b i - a) * z.2)
  have hb : ∀ i z, |H i z| ≤ 1 := fun i _ => hg i _
  have ho : ∀ i z t, H i (z + (t, v i t)) = H i z := by
    intro i z t
    change g i (z.1 + t + (b i - a) * (z.2 + t / (a - b i))) =
      g i (z.1 + (b i - a) * z.2)
    congr 1
    have he := mul_div_cancel₀ t (sub_ne_zero.mpr (ha i))
    linear_combination -he
  have he : (𝔼 n, 𝔼 d, w d * (f (n + a * d) * ∏ i, g i (n + b i * d))) =
      𝔼 u, 𝔼 d, (f u * w d) * ∏ i, H i (u, d) := by
    rw [Finset.expect_comm, Finset.expect_comm univ univ (fun u d =>
      (f u * w d) * ∏ i, H i (u, d))]
    apply Finset.expect_congr rfl
    intro d _
    apply Fintype.expect_equiv (Equiv.addRight (a * d))
    intro n
    rw [mul_left_comm, ← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change g i (n + b i * d) = g i (n + a * d + (b i - a) * d)
    congr 1
    ring
  rw [he]
  exact e396_two_row_cs v f w H hb ho

end
end

              
section
open scoped BigOperators
open Finset Filter
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_Iform (x : Option ι → ZMod N) (T : Finset ι) : ℕ :=
  (x none).val + ∑ i ∈ T, (x (some i)).val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wrap (x : Option ι → ZMod N) (T : Finset ι) : Fin (Fintype.card ι + 1) :=
  ⟨e396_Iform x T / N, by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos _)]
    have hh : ∑ i ∈ T, (x (some i)).val ≤ Fintype.card ι * N := calc
      _ ≤ ∑ _ ∈ T, N := sum_le_sum (fun i _ => (x (some i)).val_lt.le)
      _ = T.card * N := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ T.card_le_univ
    unfold e396_Iform
    rw [Nat.succ_mul]
    have := (x none).val_lt
    omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_intercept (N : ℕ) (d : Finset ι → Fin (Fintype.card ι + 1)) (T : Finset ι) : ℤ :=
  -(↑(N * (d T).val) : ℤ)

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wrap_mod (x : Option ι → ZMod N) (T : Finset ι) (p : ℕ) :
    e396_form (e396_intercept N (e396_wrap x)) (e396_red p x) T =
      (((x none + ∑ i ∈ T, x (some i)).val : ℕ) : ZMod p) := by
  let A := e396_Iform x T
  have he : x none + ∑ i ∈ T, x (some i) = (A : ZMod N) := by
    simp [A, e396_Iform]
  rw [he, ZMod.val_natCast]
  have hi := congrArg (fun z : ℕ => (z:ZMod p)) (Nat.mod_add_div A N)
  have hc : e396_form (e396_intercept N (e396_wrap x)) (e396_red p x) T =
      (A : ZMod p) - (↑(N * (A / N)) : ZMod p) := by
    simp only [e396_form, e396_red, e396_intercept, e396_wrap, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]
    congr 1
    simp [A, e396_Iform]
  rw [hc, sub_eq_iff_eq_add]
  simpa only [Nat.cast_add] using hi.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wrap_part (w : ZMod N → ℝ) (d : Finset ι → Fin (Fintype.card ι + 1))
    (x : Option ι → ZMod N) : ℝ :=
  if e396_wrap x = d then ∏ T : Finset ι, w (x none + ∑ i ∈ T, x (some i)) else 0

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wrap_le (w : ZMod N → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : ∀ x, w x ≤ Real.log N) (d : Finset ι → Fin (Fintype.card ι + 1))
    (x : Option ι → ZMod N) :
    e396_wrap_part w d x ≤ (Real.log N) ^ (2 ^ Fintype.card ι) := by
  have hn : 0 ≤ Real.log N := (hw₀ 0).trans (hw 0)
  unfold e396_wrap_part
  split
  · calc
      _ ≤ ∏ _T : Finset ι, Real.log N := Finset.prod_le_prod₀ (fun _ _ => hw₀ _) (fun _ _ => hw _)
      _ = _ := by simp [Fintype.card_finset]
  · positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wrap_off (w : ZMod N → ℝ)
    (hs : ∀ z, w z ≠ 0 → Nat.Prime z.val ∧ Nat.sqrt N < z.val)
    (d : Finset ι → Fin (Fintype.card ι + 1)) (p : ℕ)
    (hp : Nat.Prime p) (hpt : p ≤ Nat.sqrt N) (x : Option ι → ZMod N)
    (hb : e396_bad (e396_intercept N d) p x = 1) :
    e396_wrap_part w d x ≤ 0 := by
  unfold e396_wrap_part
  split
  · next he =>
    subst d
    have : Fact (Nat.Prime p) := ⟨hp⟩
    simp only [e396_bad_eq, e396_hit, e396_wrap_mod, prod_eq_zero_iff, mem_univ, true_and,
      ite_eq_left_iff, zero_ne_one, imp_false, not_not, ZMod.natCast_eq_zero_iff] at hb
    obtain ⟨T, ht⟩ := hb
    have hz : w (x none + ∑ i ∈ T, x (some i)) = 0 := by
      by_contra hn
      obtain ⟨hpz, hg⟩ := hs _ hn
      exact (lt_irrefl _) ((hpt.trans_lt hg).trans_eq ((Nat.prime_dvd_prime_iff_eq hp hpz).mp ht).symm)
    exact le_of_eq (prod_eq_zero (mem_univ T) hz)
  · exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wrap_sum (w : ZMod N → ℝ) :
    e396_full_cube ι w =
      ∑ d : Finset ι → Fin (Fintype.card ι + 1), 𝔼 x, e396_wrap_part w d x := by
  rw [← expect_sum_comm]
  simp [e396_full_cube, e396_wrap_part]
end
end

               
section
open scoped BigOperators
open Finset Nat
noncomputable section

variable {Ω : Type*} [Fintype Ω]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_expect_sum {α : Type*} (T : Finset α) (f : Ω → α → ℝ) :
    (𝔼 x, ∑ t ∈ T, f x t) = ∑ t ∈ T, 𝔼 x, f x t := by
  simp only [Finset.expect, ← smul_sum]
  rw [sum_comm]

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_expand (S : Finset ℕ) (g b : ℕ → ℝ) (bad : ℕ → Ω → ℝ)
    (E : ℝ)
    (hcrt : ∀ T ⊆ S, |(𝔼 x, ∏ p ∈ T, bad p x) - ∏ p ∈ T, g p| ≤ E) :
    (𝔼 x, ∏ p ∈ S, (1 + b p * bad p x)) ≤
      (∏ p ∈ S, (1 + b p * g p)) + (∏ p ∈ S, (1 + |b p|)) * E := by
  simp only [Finset.prod_one_add, Finset.prod_mul_distrib]
  rw [e396_sieve_expect_sum, sum_mul, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro T hT
  rw [← Finset.mul_expect, ← sub_le_iff_le_add', ← mul_sub, ← Finset.abs_prod]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hcrt T (mem_powerset.mp hT)) (abs_nonneg _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sieve_pair_coef (g : ℕ → ℝ) (A B : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ A ∩ B then (1 - (g p)⁻¹)^2 - 1 else -(g p)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sieve_test (g : ℕ → ℝ) (bad : ℕ → Ω → ℝ) (A : Finset ℕ) (x : Ω) : ℝ :=
  ∏ p ∈ A, (1 - (g p)⁻¹ * bad p x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sieve_mass (g : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∏ p ∈ A, (g p / (1 - g p))

omit [Fintype Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_pair_product (g : ℕ → ℝ) (bad : ℕ → Ω → ℝ)
    (A B : Finset ℕ) (x : Ω) (hbad : ∀ p ∈ A ∪ B, bad p x = 0 ∨ bad p x = 1) :
    e396_sieve_test g bad A x * e396_sieve_test g bad B x =
      ∏ p ∈ A ∪ B, (1 + e396_sieve_pair_coef g A B p * bad p x) := by
  let f := fun p => 1 - (g p)⁻¹ * bad p x
  have he : (∏ p ∈ A ∩ B, f p) = ∏ p ∈ A ∪ B, if p ∈ A ∩ B then f p else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext p
    simp
    tauto
  unfold e396_sieve_test
  rw [← prod_union_inter, he, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rcases hbad p hp with h|h <;> by_cases hi : p ∈ A ∩ B <;>
    simp [e396_sieve_pair_coef, f, hi, h] <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_pair_main (g : ℕ → ℝ) (A B : Finset ℕ)
    (hg : ∀ p ∈ A ∪ B, 0 < g p ∧ g p < 1) :
    (∏ p ∈ A ∪ B, (1 + e396_sieve_pair_coef g A B p * g p)) =
      if A = B then (e396_sieve_mass g A)⁻¹ else 0 := by
  split_ifs with he
  · subst B
    rw [union_idempotent, e396_sieve_mass, ← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    obtain ⟨hl,hu⟩ := hg p (mem_union_left _ hp)
    rw [e396_sieve_pair_coef, ite_eq_left (mem_inter.mpr ⟨hp,hp⟩), inv_div]
    field_simp
    ring
  · obtain ⟨p,hp,hp'⟩ : ∃ p ∈ A ∪ B, p ∉ A ∩ B := by
      by_contra! h
      apply he
      ext p
      specialize h p
      simp only [mem_union,mem_inter] at h
      tauto
    apply prod_eq_zero hp
    have h := (hg p hp).1.ne'
    simp [e396_sieve_pair_coef,hp',h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_pair_bound (g : ℕ → ℝ) (A B : Finset ℕ)
    (hg : ∀ p ∈ A ∪ B, 2 ≤ (p:ℝ) ∧ 0 < g p ∧ g p < 1 ∧ 1 ≤ (p:ℝ) * g p) :
    (∏ p ∈ A ∪ B, (1 + |e396_sieve_pair_coef g A B p|)) ≤
      ((∏ p ∈ A ∪ B, p : ℕ) : ℝ)^2 := by
  rw [Nat.cast_prod, ← prod_pow]
  apply Finset.prod_le_prod₀ (fun p _ => by positivity)
  intro p hp
  obtain ⟨hp2,hg0,hg1,hg2⟩ := hg p hp
  have hi : (g p)⁻¹ ≤ (p:ℝ) := (inv_le_iff_one_le_mul₀ hg0).mpr hg2
  have hj : 0 < (g p)⁻¹ := inv_pos.mpr hg0
  rw [e396_sieve_pair_coef]
  split_ifs
  · rw [← le_sub_iff_add_le', abs_le]
    constructor
    · nlinarith [sq_nonneg ((g p)⁻¹ - 1)]
    · nlinarith [mul_self_le_mul_self hj.le hi]
  · rw [abs_neg, abs_of_pos hj]
    nlinarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_mass_pos (g : ℕ → ℝ) (A : Finset ℕ)
    (hg : ∀ p ∈ A, 0 < g p ∧ g p < 1) : 0 < e396_sieve_mass g A :=
  Finset.prod_pos fun p hp => div_pos (hg p hp).1 (sub_pos.mpr (hg p hp).2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_pair (g : ℕ → ℝ) (bad : ℕ → Ω → ℝ)
    (A B : Finset ℕ) {z : ℕ} (hA : ∏ p ∈ A, p ≤ z) (hB : ∏ p ∈ B, p ≤ z)
    (hg : ∀ p ∈ A ∪ B, 2 ≤ (p:ℝ) ∧ 0 < g p ∧ g p < 1 ∧ 1 ≤ (p:ℝ) * g p)
    (hbad : ∀ p ∈ A ∪ B, ∀ x, bad p x = 0 ∨ bad p x = 1)
    (E : ℝ) (hE : 0 ≤ E)
    (hcrt : ∀ T ⊆ A ∪ B, (∏ p ∈ T, p) ≤ z^2 →
      |(𝔼 x, ∏ p ∈ T, bad p x) - ∏ p ∈ T, g p| ≤ E) :
    (𝔼 x, (e396_sieve_mass g A * e396_sieve_test g bad A x) *
      (e396_sieve_mass g B * e396_sieve_test g bad B x)) ≤
      (if A = B then e396_sieve_mass g A else 0) +
      (e396_sieve_mass g A * e396_sieve_mass g B) * ((z:ℝ)^4 * E) := by
  have hm : ∀ T, T ⊆ A ∪ B → (∏ p ∈ T, p) ≤ z^2 := by
    have hu : ∀ T, T ⊆ A ∪ B → (∏ p ∈ T, p) ≤ ∏ p ∈ A ∪ B, p := by
      intro T hT
      apply prod_le_prod_of_subset_of_one_le hT
      intro p hp _
      have ht : 2 ≤ p := by exact_mod_cast (hg p hp).1
      omega
    intro T hT
    apply (hu T hT).trans
    have hpos : 1 ≤ ∏ p ∈ A ∩ B, p := by
      apply one_le_prod
      intro p hp
      have ht : 2 ≤ p := by exact_mod_cast (hg p (mem_union_left _ (mem_inter.mp hp).1)).1
      omega
    calc
      _ ≤ (∏ p ∈ A ∪ B, p) * ∏ p ∈ A ∩ B, p := Nat.le_mul_of_pos_right _ hpos
      _ ≤ z^2 := by rw [prod_union_inter, sq]; exact Nat.mul_le_mul hA hB
  have hga := fun p hp => (hg p (mem_union_left B hp)).2
  have hgb := fun p hp => (hg p (mem_union_right A hp)).2
  have hma := e396_sieve_mass_pos g A (fun p hp => ⟨(hga p hp).1,(hga p hp).2.1⟩)
  have hmb := e396_sieve_mass_pos g B (fun p hp => ⟨(hgb p hp).1,(hgb p hp).2.1⟩)
  have hq := e396_sieve_expand (A ∪ B) g (e396_sieve_pair_coef g A B) bad E
    (fun T hT => hcrt T hT (hm T hT))
  rw [e396_sieve_pair_main _ _ _ (fun p hp => ⟨(hg p hp).2.1,(hg p hp).2.2.1⟩)] at hq
  have hc : (∏ p ∈ A ∪ B, (1 + |e396_sieve_pair_coef g A B p|)) ≤ (z:ℝ)^4 := by
    refine (e396_sieve_pair_bound g A B hg).trans ?_
    have ht : ((∏ p ∈ A ∪ B,p : ℕ) : ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast hm _ (Subset.refl _)
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans_eq (by ring)
  simp_rw [mul_mul_mul_comm (e396_sieve_mass g A) _ (e396_sieve_mass g B),
    e396_sieve_pair_product g bad A B _ (fun p hp => hbad p hp _)]
  rw [← Finset.mul_expect]
  apply (mul_le_mul_of_nonneg_left (hq.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hc hE) _)) (mul_pos hma hmb).le).trans
  rw [mul_add]
  split_ifs with he
  · subst B
    rw [mul_assoc, mul_inv_cancel₀ hma.ne', mul_one]
  · simp
end
end

               
section
open scoped BigOperators
open Finset Nat
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sieve_family (S : Finset ℕ) (z : ℕ) :=
  S.powerset.filter (fun T => (∏ p ∈ T, p) ≤ z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sieve_tot (S : Finset ℕ) (z : ℕ) (g : ℕ → ℝ) :=
  ∑ A ∈ e396_sieve_family S z, e396_sieve_mass g A

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_tot_pos (S : Finset ℕ) (z : ℕ) (g : ℕ → ℝ)
    (hz : 1 ≤ z) (hg : ∀ p ∈ S, 0 < g p ∧ g p < 1) : 0 < e396_sieve_tot S z g := by
  apply sum_pos (fun T hT => e396_sieve_mass_pos g T
    (fun p hp => hg p (mem_powerset.mp (mem_filter.mp hT).1 hp)))
  exact ⟨∅, by simp [hz]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_mass_log (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ S, g p < 1) :
    (∑ A ∈ S.powerset, e396_sieve_mass g A * ∑ p ∈ A, Real.log p) =
      (∏ p ∈ S, (1 + g p / (1 - g p))) * ∑ p ∈ S, g p * Real.log p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hlt := hg p (mem_insert_self _ _)
    have hs := ih (fun q hq => hg q (mem_insert_of_mem hq))
    have hx : (1 + g p / (1 - g p)) * g p = g p / (1 - g p) := by
      have hh := (sub_pos.mpr hlt).ne'
      field_simp
      ring
    rw [sum_powerset_insert hp, prod_insert hp, sum_insert hp, hs]
    have he : (∑ A ∈ S.powerset, e396_sieve_mass g (insert p A) *
        ∑ q ∈ insert p A, Real.log q) =
      (g p / (1 - g p) * Real.log p) * (∑ A ∈ S.powerset, e396_sieve_mass g A) +
      (g p / (1 - g p)) * (∑ A ∈ S.powerset, e396_sieve_mass g A * ∑ q ∈ A, Real.log q) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro A hA
      have h : p ∉ A := fun h => hp (mem_powerset.mp hA h)
      rw [e396_sieve_mass, prod_insert h, sum_insert h, e396_sieve_mass]
      ring
    have htot : (∑ A ∈ S.powerset, e396_sieve_mass g A) =
        ∏ q ∈ S, (1 + g q / (1 - g q)) := (prod_one_add S).symm
    rw [he, hs, htot]
    linear_combination -(∏ q ∈ S, (1 + g q / (1 - g q))) * Real.log p * hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_truncate (S : Finset ℕ) (z : ℕ) (g : ℕ → ℝ)
    (hz : 1 < z)
    (hg : ∀ p ∈ S, 1 ≤ p ∧ 0 < g p ∧ g p < 1)
    (hmean : 2 * (∑ p ∈ S, g p * Real.log p) ≤ Real.log z) :
    (∏ p ∈ S, (1 + g p / (1 - g p))) ≤ 2 * e396_sieve_tot S z g := by
  have hlog := Real.log_pos (by exact_mod_cast hz : 1 < (z:ℝ))
  have hl : (∑ A ∈ S.powerset, e396_sieve_mass g A) * Real.log z ≤
      e396_sieve_tot S z g * Real.log z +
      ∑ A ∈ S.powerset, e396_sieve_mass g A * ∑ p ∈ A, Real.log p := by
    rw [e396_sieve_tot, e396_sieve_family, sum_mul, sum_mul, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro A hA
    have he := fun p hp => hg p (mem_powerset.mp hA hp)
    have hm := e396_sieve_mass_pos g A (fun p hp => (he p hp).2)
    split_ifs with h
    · exact le_add_of_nonneg_right (mul_nonneg hm.le (sum_nonneg (fun p hp =>
        Real.log_nonneg (by exact_mod_cast (he p hp).1))))
    · rw [zero_add, ← Real.log_prod (fun p hp => by
        exact_mod_cast (show p ≠ 0 from Nat.ne_of_gt (he p hp).1)), ← Nat.cast_prod]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by exact_mod_cast (le_of_not_ge h))) hm.le
  have htot : (∑ A ∈ S.powerset, e396_sieve_mass g A) =
      ∏ q ∈ S, (1 + g q / (1 - g q)) := (prod_one_add S).symm
  rw [e396_sieve_mass_log S g (fun p hp => (hg p hp).2.2), htot] at hl
  have h0 : 0 ≤ ∏ p ∈ S, (1 + g p / (1 - g p)) := by
    rw [← htot]
    exact sum_nonneg fun A hA => (e396_sieve_mass_pos g A
      (fun p hp => (hg p (mem_powerset.mp hA hp)).2)).le
  apply le_of_mul_le_mul_right _ hlog
  linarith only [hl, mul_le_mul_of_nonneg_left hmean h0]
end
end

                 
section
open scoped BigOperators
open Finset Nat
noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sieve_kernel (S : Finset ℕ) (z : ℕ) (g : ℕ → ℝ) (bad : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ A ∈ e396_sieve_family S z, e396_sieve_mass g A * e396_sieve_test g bad A x

omit [Nonempty Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_square (S : Finset ℕ) (z : ℕ) (g : ℕ → ℝ) (bad : ℕ → Ω → ℝ)
    (hg : ∀ p ∈ S, 2 ≤ (p:ℝ) ∧ 0 < g p ∧ g p < 1 ∧ 1 ≤ (p:ℝ) * g p)
    (hbad : ∀ p ∈ S, ∀ x, bad p x = 0 ∨ bad p x = 1)
    (E : ℝ) (hE : 0 ≤ E)
    (hcrt : ∀ T ⊆ S, (∏ p ∈ T, p) ≤ z^2 →
      |(𝔼 x, ∏ p ∈ T, bad p x) - ∏ p ∈ T, g p| ≤ E) :
    (𝔼 x, (e396_sieve_kernel S z g bad x)^2) ≤
      e396_sieve_tot S z g + (e396_sieve_tot S z g)^2 * ((z:ℝ)^4 * E) := by
  let F := e396_sieve_family S z
  let m := e396_sieve_mass g
  let t := fun A x => m A * e396_sieve_test g bad A x
  let R := (z:ℝ)^4 * E
  calc
    _ = ∑ A ∈ F, ∑ B ∈ F, 𝔼 x, t A x * t B x := by
      change (𝔼 x, (∑ A ∈ F, t A x)^2) = _
      simp_rw [sq, sum_mul, mul_sum, e396_sieve_expect_sum]
    _ ≤ ∑ A ∈ F, ∑ B ∈ F, ((if A = B then m A else 0) + m A * m B * R) := by
      apply sum_le_sum
      intro A hA
      apply sum_le_sum
      intro B hB
      obtain ⟨ha,hza⟩ := mem_filter.mp hA
      obtain ⟨hb,hzb⟩ := mem_filter.mp hB
      have hh := union_subset (mem_powerset.mp ha) (mem_powerset.mp hb)
      exact e396_sieve_pair g bad A B hza hzb (fun p hp => hg p (hh hp))
        (fun p hp => hbad p (hh hp)) E hE (fun T ht => hcrt T (ht.trans hh))
    _ = _ := by
      change _ = (∑ A ∈ F, m A) + (∑ A ∈ F, m A)^2 * R
      simp only [sum_add_distrib, sq, sum_mul, mul_sum, sum_ite_eq]
      simp
      rw [sum_comm]

omit [Nonempty Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sieve_finite (S : Finset ℕ) (z : ℕ) (hz : 1 ≤ z) (g : ℕ → ℝ)
    (bad : ℕ → Ω → ℝ) (f : Ω → ℝ) (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hg : ∀ p ∈ S, 2 ≤ (p:ℝ) ∧ 0 < g p ∧ g p < 1 ∧ 1 ≤ (p:ℝ) * g p)
    (hbad : ∀ p ∈ S, ∀ x, bad p x = 0 ∨ bad p x = 1)
    (hcrt : ∀ T ⊆ S, (∏ p ∈ T, p) ≤ z^2 →
      |(𝔼 x, ∏ p ∈ T, bad p x) - ∏ p ∈ T, g p| ≤ E)
    (hf : ∀ x, f x ≤ M) (hoff : ∀ p ∈ S, ∀ x, bad p x = 1 → f x ≤ 0) :
    (𝔼 x, f x) ≤ M * ((e396_sieve_tot S z g)⁻¹ + (z:ℝ)^4 * E) := by
  let B := e396_sieve_tot S z g
  let W := e396_sieve_kernel S z g bad
  have hb : 0 < B := e396_sieve_tot_pos S z g hz
    (fun p hp => ⟨(hg p hp).2.1,(hg p hp).2.2.1⟩)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
  calc
    _ = 𝔼 x, f x * B^2 := Finset.expect_mul _ _ _
    _ ≤ 𝔼 x, M * (W x)^2 := by
      apply expect_le_expect
      intro x _
      by_cases h : ∃ p ∈ S, bad p x = 1
      · obtain ⟨p,hp,hx⟩ := h
        exact (mul_nonpos_of_nonpos_of_nonneg (hoff p hp x hx) (sq_nonneg _)).trans (by positivity)
      have hW : W x = B := by
        apply sum_congr rfl
        intro A hA
        have hn : e396_sieve_test g bad A x = 1 := by
          apply prod_eq_one
          intro p hp
          have hpS := mem_powerset.mp (mem_filter.mp hA).1 hp
          have hx := (hbad p hpS x).resolve_right (fun ht => h ⟨p,hpS,ht⟩)
          simp [hx]
        rw [hn,mul_one]
      rw [hW]
      exact mul_le_mul_of_nonneg_right (hf x) (sq_nonneg _)
    _ = M * (𝔼 x, (W x)^2) := (Finset.mul_expect _ _ _).symm
    _ ≤ M * (B + B^2 * ((z:ℝ)^4 * E)) :=
      mul_le_mul_of_nonneg_left (e396_sieve_square S z g bad hg hbad E hE hcrt) hM
    _ = _ := by
      change _ = M * (B⁻¹ + (z:ℝ)^4 * E) * B^2
      field_simp
end
end
