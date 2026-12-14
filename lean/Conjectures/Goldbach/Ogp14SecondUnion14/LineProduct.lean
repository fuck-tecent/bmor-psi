import Conjectures.Goldbach.Ogp14SecondUnion14.RootBound

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel ArtinTwo Finset
open scoped Classical Matrix
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [hp : Fact ell.Prime]

def lineX (vec : Vec ell) (scalar : (ZMod ell)ˣ) : qbar :=
  (torsionPoint ell (scalar.val • vec)).xCoord

def lineSet (vec : Vec ell) : Finset qbar := univ.image (lineX vec)

lemma line_point {vec : Vec ell} (nz : vec ≠ 0) (scalar : (ZMod ell)ˣ) :
    torsionPoint ell (scalar.val • vec) ≠ 0 := by
  intro zero
  exact smul_ne_zero scalar.ne_zero nz (torsion_inj (zero.trans (map_zero _).symm))

lemma line_coords {vec : Vec ell} (nz : vec ≠ 0) (scalar : (ZMod ell)ˣ) :
    ∃ ord, ∃ good : geometric.Nonsingular (lineX vec scalar) ord,
      torsionPoint ell (scalar.val • vec) = Point.some _ _ good := by
  unfold lineX
  cases eq : torsionPoint ell (scalar.val • vec) with
  | zero => exact (line_point nz scalar eq).elim
  | some absc ord good => exact ⟨ord,good,rfl⟩

lemma line_neg (vec : Vec ell) (scalar : (ZMod ell)ˣ) :
    torsionPoint ell ((-scalar).val • vec) = -torsionPoint ell (scalar.val • vec) := by
  rw [Units.val_neg,neg_smul,map_neg]

lemma line_count {vec : Vec ell} (nz : vec ≠ 0) (odd : Odd ell) :
    2 * (lineSet vec).card = ell - 1 := by
  have diff (scalar : (ZMod ell)ˣ) : scalar ≠ -scalar := by
    intro same
    have two : (2 : ZMod ell) ≠ 0 := by
      intro zero
      have dvd := (ZMod.natCast_eq_zero_iff 2 ell).mp (by simpa using zero)
      have eq := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp dvd
      exact (by decide : ¬ Odd 2) (eq ▸ odd)
    have eq : scalar.val = -scalar.val := congrArg Units.val same
    exact mul_ne_zero two scalar.ne_zero (by linear_combination eq)
  have size (absc : qbar) (mem : absc ∈ lineSet vec) :
      (univ.filter fun scalar => lineX vec scalar = absc).card = 2 := by
    obtain ⟨scalar,_,rfl⟩ := mem_image.mp mem
    have pair : (univ.filter fun other => lineX vec other = lineX vec scalar) = {scalar,-scalar} := by
      ext other
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro same
        rcases Point.eq_or_eq_neg_of_xCoord_eq (line_point nz other) (line_point nz scalar) same with equal | opp
        · exact .inl (Units.ext (smul_left_injective (ZMod ell) nz (torsion_inj equal)))
        · rw [← line_neg] at opp
          exact .inr (Units.ext (smul_left_injective (ZMod ell) nz (torsion_inj opp)))
      · rintro (rfl | rfl)
        · rfl
        · rw [lineX,line_neg,Point.xCoord_neg]
          rfl
    rw [pair,card_pair (diff scalar)]
  have count := sum_card_fiberwise_eq_card_filter univ (lineSet vec) (lineX vec)
  have all (scalar : (ZMod ell)ˣ) : lineX vec scalar ∈ lineSet vec := mem_image_of_mem _ (mem_univ _)
  rw [sum_congr rfl size,sum_const,smul_eq_mul,filter_true_of_mem (fun _ _ => all _),card_univ,
    ZMod.card_units,mul_comm] at count
  exact count

lemma line_galois {vec : Vec ell} {character : GQ →* (ZMod ell)ˣ} (act : ActsOn vec character)
    (elem : GQ) (absc : qbar) (mem : absc ∈ lineSet vec) : elem absc ∈ lineSet vec := by
  obtain ⟨scalar,_,rfl⟩ := mem_image.mp mem
  refine mem_image.mpr ⟨scalar * character elem,mem_univ _,?_⟩
  rw [lineX,lineX,Units.val_mul,mul_smul,← act,← Matrix.mulVec_smul,linear_spec]
  cases torsionPoint ell (scalar.val • vec) with
  | zero => simp [← Point.zero_def]
  | some => rw [galoisAct,Point.mapEquiv_apply,Point.map_some,Point.xCoord_some,Point.xCoord_some]; rfl

lemma product_fixed {vec : Vec ell} {character : GQ →* (ZMod ell)ˣ} (act : ActsOn vec character)
    (elem : GQ) : elem (∏ absc ∈ lineSet vec, absc) = ∏ absc ∈ lineSet vec, absc := by
  rw [map_prod]
  apply prod_bij (fun absc _ => elem absc)
  · exact line_galois act elem
  · exact fun _ _ _ _ eq => elem.injective eq
  · intro absc mem
    exact ⟨elem⁻¹ absc,line_galois act elem⁻¹ _ mem,elem.apply_symm_apply absc⟩
  · exact fun _ _ => rfl

variable {prime : Nat.Primes}

lemma product_norm (emb : EmbP prime) {vec : Vec prime.val} (nz : vec ≠ 0) {absc ord : qbar}
    (good : geometric.Nonsingular absc ord) (eq : torsionPoint prime.val vec = Point.some absc ord good)
    (high : 1 < ‖emb absc‖) :
    ∏ root ∈ lineSet vec, ‖emb root‖ = ‖emb absc‖ ^ (lineSet vec).card := by
  rw [← prod_const]
  refine prod_congr rfl fun root mem => ?_
  obtain ⟨scalar,_,rfl⟩ := mem_image.mp mem
  obtain ⟨other,valid,value⟩ := line_coords nz scalar
  exact (scalar_estimates emb good eq high scalar valid value).1

lemma norm_radius (emb : EmbP prime) (odd : Odd prime.val) {vec : Vec prime.val}
    {character : GQ →* (ZMod prime.val)ˣ} (act : ActsOn vec character) {absc ord : qbar}
    (good : geometric.Nonsingular absc ord) (eq : torsionPoint prime.val vec = Point.some absc ord good)
    (high : 1 < ‖emb absc‖) : ‖emb absc / emb ord‖ ^ (prime.val - 1) = ‖(prime.val : Qpbar prime.val)‖ := by
  have nz : vec ≠ 0 := by
    intro zero
    rw [zero,map_zero] at eq
    exact Point.some_ne_zero good eq.symm
  have count := line_count nz odd
  have cardPos : 0 < (lineSet vec).card := by have := prime.property.one_lt; omega
  let prodX := ∏ root ∈ lineSet vec, root
  have fixed : (emb prodX)⁻¹ ∈ unram prime.val := by
    rw [mem_unram]
    intro elem _
    rw [map_inv₀,← resQ_apply]
    exact congrArg (fun val => (emb val)⁻¹) (product_fixed act _)
  have normEq : ‖emb prodX‖ = ‖emb absc‖ ^ (lineSet vec).card := by
    unfold prodX
    rw [map_prod,norm_prod,product_norm emb nz good eq high]
  have normHigh : 1 < ‖emb prodX‖ := by rw [normEq]; exact one_lt_pow₀ high cardPos.ne'
  have low : ‖(emb prodX)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ normHigh
  have upper := unram_bound fixed low
  have bound := division_bound emb odd (lineSet vec) (by
    intro root mem
    obtain ⟨scalar,_,rfl⟩ := mem_image.mp mem
    obtain ⟨other,valid,value⟩ := line_coords nz scalar
    exact ⟨other,valid,by rw [← value,torsion_zero]⟩)
  rw [product_norm emb nz good eq high,← normEq] at bound
  have exactNorm : ‖emb prodX‖⁻¹ = ‖(prime.val : Qpbar prime.val)‖ := by
    rw [norm_inv] at upper
    refine le_antisymm upper ((mul_le_mul_iff_left₀ (zero_lt_one.trans normHigh)).mp ?_)
    rwa [inv_mul_cancel₀ (zero_lt_one.trans normHigh).ne']
  obtain ⟨zoom,scale,unit⟩ := choose_scale emb good high
  rw [scale,norm_mul,norm_pow] at unit
  have single : ‖emb absc / emb ord‖ ^ 2 = ‖emb absc‖⁻¹ := eq_inv_of_mul_eq_one_left unit
  rw [← count,pow_mul,single,inv_pow,← normEq,exactNorm]

theorem estimates_odd (prime : Nat.Primes) (odd : Odd prime.val) : ParameterEstimates prime.val := by
  intro emb vec character act absc ord good eq high
  exact ⟨norm_radius emb odd act good eq high,fun elem _ => conjugate_estimate (prime := prime) emb act good eq high elem⟩

theorem formal_character (ell : ℕ) [hp : Fact ell.Prime] : FormalCharacter ell := by
  by_cases same : ell = 2
  · subst ell
    intro emb vec character act absc ord good pt high elem mem
    have card : Fintype.card (ZMod 2)ˣ = 1 := by rw [ZMod.card_units]
    exact (Fintype.card_le_one_iff_subsingleton.mp card.le).elim _ _
  · exact formal_of_parameter (estimates_odd ⟨ell,hp.out⟩ (hp.out.odd_of_ne_two same))

theorem full_image : FullImage := fun ell _ =>
  full_at_of_local (bad_of_nodal (nodal_torsion ell)) (level_of_formal (formal_character ell))

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
