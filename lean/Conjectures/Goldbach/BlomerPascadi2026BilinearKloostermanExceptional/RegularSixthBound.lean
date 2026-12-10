import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SquarefullDecomposition
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixthGroupTrace

section

namespace BlomerPascadiResearch

def sixthAdmissible (c d : ℕ) : Prop :=
  (d:ℝ) ≤ (c:ℝ)^(13/16:ℝ) ∧
  (Nat.floorRoot 2 (c*d):ℝ) ≤ (c:ℝ)^(13/16:ℝ) ∧
  (Nat.floorRoot 2 (c*d):ℝ)*(c:ℝ)^(3/16:ℝ) ≤ (d:ℝ)^2

theorem sixth_level_exists {q D : ℕ} (hq : Squarefree q) (hD : 0<D)
    (hc : q.Coprime D) (hfull : ∀ p,D.factorization p≠1)
    (hsize : ((q*D:ℕ):ℝ)^(3/16:ℝ) ≤ D) :
    ∃ e d : ℕ, 0<e ∧ 0<d ∧ e*d=D ∧ e ∣ d ∧ sixthAdmissible (q*D) d := by
  let c := q*D
  have hcN : 0<c := Nat.mul_pos (Nat.pos_of_ne_zero hq.ne_zero) hD
  have hc0 : 0<(c:ℝ) := by exact_mod_cast hcN
  have hc1 : 1≤(c:ℝ) := by exact_mod_cast hcN
  have hDc : (D:ℝ)≤c := by exact_mod_cast Nat.le_of_dvd hcN (dvd_mul_left D q)
  by_cases hmid : (D:ℝ) ≤ (c:ℝ)^(13/16:ℝ)
  · refine ⟨1,D,by decide,hD,one_mul _,one_dvd _,?_⟩
    unfold sixthAdmissible
    rw [squarefree_full_level hq hD hc]
    exact ⟨hmid,hmid,by simpa only [pow_two] using mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg D)⟩
  let e := Nat.floorRoot 2 D
  let d := Nat.ceilRoot 2 D
  let f := Nat.floorRoot 2 (c*d)
  have he : 0<e := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide,hD.ne'⟩)
  have hd : 0<d := Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide,hD.ne'⟩)
  obtain ⟨hed,hdiv⟩ := floor_ceil_split hD
  obtain ⟨hd3,hf5,hf4⟩ := powerful_level_choice hq hD hc hfull
  have h₁ : (d:ℝ)^3 ≤ (D:ℝ)^2 := by exact_mod_cast Nat.le_of_dvd (pow_pos hD 2) hd3
  have h₂ : (f:ℝ)^5 ≤ (D:ℝ)^4 := by exact_mod_cast Nat.le_of_dvd (pow_pos hD 4) hf5
  have h₃ : (D:ℝ)*(f:ℝ)^4 ≤ (d:ℝ)^8 := by exact_mod_cast Nat.le_of_dvd (pow_pos hd 8) hf4
  have hfac (a : ℝ) (k : ℕ) : ((c:ℝ)^a)^k=(c:ℝ)^(a*k) := (Real.rpow_mul_natCast hc0.le a k).symm
  refine ⟨e,d,he,hd,hed,hdiv,?_,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (Real.rpow_nonneg hc0.le _)
    calc
      _ ≤ (D:ℝ)^2 := h₁
      _ ≤ (c:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDc _
      _ ≤ _ := by rw [hfac,← Real.rpow_natCast (c:ℝ) 2]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  · apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg hc0.le _)
    calc
      _ ≤ (D:ℝ)^4 := h₂
      _ ≤ (c:ℝ)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDc _
      _ ≤ _ := by rw [hfac,← Real.rpow_natCast (c:ℝ) 4]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  · have hsmall : (c:ℝ)^((3/16:ℝ)*4) ≤ D := (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : (3/16:ℝ)*4≤13/16)).trans (le_of_not_ge hmid)
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (sq_nonneg _)
    change ((f:ℝ)*(c:ℝ)^(3/16:ℝ))^4 ≤ ((d:ℝ)^2)^4
    rw [mul_pow,hfac]
    calc
      _ ≤ (f:ℝ)^4*D := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := mul_comm _ _
      _ ≤ (d:ℝ)^8 := h₃
      _ = _ := by ring

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups

namespace BlomerPascadiResearch

theorem root_level_envelope {c d t : ℕ} (hc : 0<c) (hd : 0<d) (ht : 0<t) (hdt : d ∣ t) (htc : t ∣ c)
    (H : ℕ) :
    (Nat.floorRoot 2 (c*t):ℝ)*(1+(H:ℝ)^2/t+(H:ℝ)^4/(t:ℝ)^3) ≤
      (c:ℝ)+(H:ℝ)^2*((Nat.floorRoot 2 (c*d):ℝ)/d)+(H:ℝ)^4*((Nat.floorRoot 2 (c*d):ℝ)/(d:ℝ)^3) := by
  let F := (Nat.floorRoot 2 (c*d):ℝ)
  let K := (Nat.floorRoot 2 (c*t):ℝ)
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have hdtR : (d:ℝ)≤t := by exact_mod_cast Nat.le_of_dvd ht hdt
  have hK : K≤c := by dsimp [K]; exact_mod_cast square_level_le_modulus hc htc
  have hF : 0≤F := by dsimp [F]; positivity
  have hcmp := Nat.le_of_dvd (Nat.mul_pos ht (Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide,(Nat.mul_pos hc hd).ne'⟩)))
    (square_level_monotone hc hd ht hdt)
  have h₁ : K/t ≤ F/d := by
    apply (div_le_div_iff₀ htR hdR).mpr
    simpa only [F,K,mul_comm] using (show (d:ℝ)*(Nat.floorRoot 2 (c*t):ℝ) ≤ (t:ℝ)*(Nat.floorRoot 2 (c*d):ℝ) by exact_mod_cast hcmp)
  have h₃ : K/(t:ℝ)^3 ≤ F/(d:ℝ)^3 := by
    calc
      _ = (K/t)/(t:ℝ)^2 := by ring
      _ ≤ (F/d)/(d:ℝ)^2 := div_le_div₀ (div_nonneg hF hdR.le) h₁ (sq_pos_of_pos hdR) (pow_le_pow_left₀ hdR.le hdtR 2)
      _ = _ := by ring
  change K*(1+(H:ℝ)^2/t+(H:ℝ)^4/(t:ℝ)^3) ≤ (c:ℝ)+(H:ℝ)^2*(F/d)+(H:ℝ)^4*(F/(d:ℝ)^3)
  calc
    _ = K+(H:ℝ)^2*(K/t)+(H:ℝ)^4*(K/(t:ℝ)^3) := by ring
    _ ≤ _ := by gcongr

theorem sixth_scalar_level_mass {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ (c d H : ℕ) [NeZero c], 0<d → 0<H → ∀ S : Finset SixShifts,
      (∀ z ∈ S, z ∈ sixBox H ∧ d ∣ scalarModulus (sixGramWord c z)) →
      (∑ z ∈ S, (Nat.floorRoot 2 (c*scalarModulus (sixGramWord c z)):ℝ)) ≤
        c.divisors.card * (C*(c:ℝ)^η*(H:ℝ)^2) *
        ((c:ℝ)+(H:ℝ)^2*((Nat.floorRoot 2 (c*d):ℝ)/d)+(H:ℝ)^4*((Nat.floorRoot 2 (c*d):ℝ)/(d:ℝ)^3)) := by
  obtain ⟨C,hC,hcount⟩ := six_scalar_count hη
  refine ⟨C,hC,?_⟩
  intro c d H _ hd hH S hS
  classical
  let ℓ (z : SixShifts) := scalarModulus (sixGramWord c z)
  let F (t : ℕ) := (Nat.floorRoot 2 (c*t):ℝ)
  let X := C*(c:ℝ)^η*(H:ℝ)^2
  let Y := (c:ℝ)+(H:ℝ)^2*(F d/d)+(H:ℝ)^4*(F d/(d:ℝ)^3)
  have hX : 0≤X := by dsimp [X]; positivity
  have hY : 0≤Y := by dsimp [Y,F]; positivity
  have hc := Nat.pos_of_ne_zero (NeZero.ne c)
  have hm (z : SixShifts) (_ : z∈S) : ℓ z ∈ c.divisors :=
    Nat.mem_divisors.mpr ⟨scalar_modulus_dvd _,hc.ne'⟩
  have hB (t : ℕ) (ht : t∈c.divisors) : (∑ z ∈ S.filter (fun z => ℓ z=t),F (ℓ z)) ≤ X*Y := by
    let E := S.filter fun z => ℓ z=t
    obtain he | hne := E.eq_empty_or_nonempty
    · change (∑ z ∈ E,F (ℓ z)) ≤ X*Y; rw [he,Finset.sum_empty]; exact mul_nonneg hX hY
    obtain ⟨z₀,hz₀⟩ := hne
    have ht0 := Nat.pos_of_mem_divisors ht
    have htc := Nat.dvd_of_mem_divisors ht
    have hdt : d ∣ t := (Finset.mem_filter.mp hz₀).2 ▸ (hS z₀ (Finset.mem_filter.mp hz₀).1).2
    let : NeZero t := ⟨ht0.ne'⟩
    let P := E.image sixShuffle
    have hp (v : SixShifts) (hv : v∈P) : v ∈ sixBox H ∧ ∃ γ : ZMod t, sixWordMatrix t v=γ • (1:Matrix (Fin 2) (Fin 2) (ZMod t)) := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hzS,heq⟩ := Finset.mem_filter.mp hz
      exact ⟨six_shuffle_box (hS z hzS).1,gram_scalar_level htc z (heq ▸ dvd_rfl)⟩
    have hcard : P.card=E.card := Finset.card_image_of_injective _ six_shuffle_injective
    have hp' := hcount t H hH P hp
    rw [hcard] at hp'
    let K := 1+(H:ℝ)^2/t+(H:ℝ)^4/(t:ℝ)^3
    have hK : 0≤K := by dsimp [K]; positivity
    have htcR : (t:ℝ)≤c := by exact_mod_cast Nat.le_of_dvd hc htc
    have hco : (E.card:ℝ) ≤ X*K := hp'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg t) htcR hη.le) hC.le) (sq_nonneg _)) hK)
    calc
      _ = ∑ _z ∈ E,F t := Finset.sum_congr rfl (fun z hz => congrArg F (Finset.mem_filter.mp hz).2)
      _ = (E.card:ℝ)*F t := by simp
      _ ≤ (X*K)*F t := mul_le_mul_of_nonneg_right hco (Nat.cast_nonneg _)
      _ = X*(F t*K) := by ring
      _ ≤ X*Y := mul_le_mul_of_nonneg_left (root_level_envelope hc hd ht0 hdt htc H) hX
  change (∑ z ∈ S,F (ℓ z)) ≤ (c.divisors.card:ℝ)*X*Y
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun z => F (ℓ z))]
  calc
    _ ≤ ∑ _t ∈ c.divisors,X*Y := Finset.sum_le_sum hB
    _ = _ := by simp [mul_assoc]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

theorem ring_character_count {c : ℕ} [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]
    (g : SL(2,ZMod c)) : (ringMatrixAction c g).trace = ((fixedRingLines g).card:ℂ) := by
  have hi (x : RingLine (ZMod c)) : g⁻¹ • x=x ↔ g • x=x := by rw [inv_smul_eq_iff,eq_comm]
  simp only [Matrix.trace,Matrix.diag,ringMatrixAction,matrix_action_apply,ringHilbert,permutation_hilbert_matrix,hi,
    Finset.sum_boole,fixedRingLines]
  congr 2
  ext x
  simp

theorem regular_sixth_estimate {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ (c d H : ℕ) [NeZero c] [NeZero d] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]
      (hd : d ∣ c) [Fintype (modulusHom hd).range] [DecidableEq (modulusHom hd).range], 0<H →
      ‖((regularGram (modulusHom hd).rangeRestrict H)^3).trace‖ ≤
        C*(c:ℝ)^η*(d:ℝ)^3*d.divisors.card*(c.divisors.card:ℝ)^3*(H:ℝ)^8*
        ((c:ℝ)+(H:ℝ)^2*((Nat.floorRoot 2 (c*d):ℝ)/d)+(H:ℝ)^4*((Nat.floorRoot 2 (c*d):ℝ)/(d:ℝ)^3)) := by
  obtain ⟨C,hC,hm⟩ := sixth_scalar_level_mass hη
  refine ⟨C,hC,?_⟩
  intro c d H _ _ _ _ hd _ _ hH
  classical
  let π := (modulusHom hd).rangeRestrict
  let W := sixGramWord c
  let Q := (Fintype.card (modulusHom hd).range:ℝ)
  let S := (sixBox H).filter fun z => π (W z)=1
  let f (z : SixShifts) := (Nat.floorRoot 2 (c*scalarModulus (W z)):ℝ)
  let T := (c.divisors.card:ℝ)
  let Y := (c:ℝ)+(H:ℝ)^2*((Nat.floorRoot 2 (c*d):ℝ)/d)+(H:ℝ)^4*((Nat.floorRoot 2 (c*d):ℝ)/(d:ℝ)^3)
  let P := Q*(H:ℝ)^6*T^2
  have hP : 0≤P := by dsimp only [P,Q,T]; positivity
  have hS (z : SixShifts) (hz : z∈S) : z∈sixBox H ∧ d ∣ scalarModulus (W z) := by
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    have he' : modulusHom hd (W z)=1 := congrArg Subtype.val he
    refine ⟨hz,(scalar_divisibility hd _).mp ?_⟩
    change isRingScalar (modulusHom hd (W z))
    rw [he']
    exact ⟨1,(one_smul _ _).symm⟩
  have htm := hm c d H (Nat.pos_of_ne_zero (NeZero.ne d)) hH S hS
  have hq : Q ≤ (d:ℝ)^3*d.divisors.card := by
    dsimp only [Q]
    have hh := modulus_image_card hd
    rw [Nat.card_eq_fintype_card] at hh
    exact_mod_cast hh
  have hs : ((regularGram π H)^3).trace =
      ∑ z ∈ S,sixGramWeight H z*((Fintype.card (modulusHom hd).range:ℂ)*((fixedRingLines (W z)).card:ℂ)) := by
    rw [regular_sixth_trace,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases he : π (W z)=1 <;> simp only [W,he,ring_character_count,ite_true,ite_false,mul_zero] at *
  have hterm (z : SixShifts) : ‖sixGramWeight H z*((Fintype.card (modulusHom hd).range:ℂ)*((fixedRingLines (W z)).card:ℂ))‖ ≤ P*f z := by
    simp only [norm_mul,Complex.norm_natCast]
    have hfix : ((fixedRingLines (W z)).card:ℝ) ≤ T^2*f z := by
      dsimp only [T,f]
      exact_mod_cast maximal_scalar_fixed_count (W z)
    change ‖sixGramWeight H z‖*(Q*_) ≤ _
    calc
      _ ≤ (H:ℝ)^6*(Q*(T^2*f z)) := by gcongr; exact six_gram_weight_norm H z
      _ = _ := by dsimp only [P]; ring
  calc
    ‖((regularGram π H)^3).trace‖ ≤ ∑ z ∈ S,P*f z := by
      rw [hs]
      exact (norm_sum_le ..).trans (Finset.sum_le_sum fun z _ => hterm z)
    _ = P*∑ z ∈ S,f z := (Finset.mul_sum ..).symm
    _ ≤ P*(T*(C*(c:ℝ)^η*(H:ℝ)^2)*Y) := mul_le_mul_of_nonneg_left htm hP
    _ = Q*(C*(c:ℝ)^η*T^3*(H:ℝ)^8*Y) := by dsimp only [P]; ring
    _ ≤ ((d:ℝ)^3*d.divisors.card)*(C*(c:ℝ)^η*T^3*(H:ℝ)^8*Y) := by
      apply mul_le_mul_of_nonneg_right hq
      dsimp only [T,Y]; positivity
    _ = _ := by dsimp only [T,Y]; ring

end BlomerPascadiResearch

end
