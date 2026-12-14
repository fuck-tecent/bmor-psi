import Conjectures.Goldbach.Ogp14SecondUnion14.NodeSlope

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel Polynomial ArtinTwo
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma division_at_node {field : Type} [Field field] {ec : WeierstrassCurve field} {val : field}
    (two : eval val ec.Ψ₂Sq = 0) (three : eval val ec.Ψ₃ = 0) {num : ℕ} (large : 2 ≤ num) :
    eval val (ec.ΨSq num) = 0 := by
  have oddRoot (idx : ℕ) (odd : Odd idx) (high : 3 ≤ idx) : eval val (ec.preΨ' idx) = 0 := by
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      by_cases base : idx = 3
      · rwa [base,preΨ'_three]
      obtain ⟨step,rfl⟩ := odd
      obtain ⟨shift,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ step by omega)
      rw [preΨ'_odd]
      by_cases even : Even shift
      · have parity : Odd (shift + 3) := by
          rw [← Nat.not_even_iff_odd,Nat.even_iff]
          rw [Nat.even_iff] at even
          omega
        have vanish := ih (shift + 3) (by omega) parity (by omega)
        simp [even,two,vanish]
      · have parity : Odd (shift + 2) := by
          rw [← Nat.not_even_iff_odd,Nat.even_iff]
          rw [Nat.even_iff] at even
          omega
        have pos : shift ≠ 0 := by rintro rfl; exact even (by decide)
        have vanish := ih (shift + 2) (by omega) parity (by omega)
        simp [even,two,vanish]
  rw [ΨSq_ofNat]
  by_cases even : Even num
  · simp [even,two]
  have high : 3 ≤ num := by
    rw [Nat.even_iff] at even
    omega
  simp [even,oddRoot num (Nat.not_even_iff_odd.mp even) high]

variable {prime : Nat.Primes} {ell : ℕ} [hp : Fact ell.Prime]

lemma geometric_eq_map : geometric = model.map (Int.castRingHom qbar) := by
  change (model.map (Int.castRingHom ℚ)).map (algebraMap ℚ qbar) = _
  rw [WeierstrassCurve.map_map]
  exact congrArg model.map (RingHom.ext_int _ _)

lemma root_lift (emb : EmbP prime) {poly : Polynomial qbar} (val : qbar)
    (unit : ‖emb poly.leadingCoeff‖ = 1) (small : ‖emb (eval val poly)‖ < 1) :
    ∃ root : qbar, eval root poly = 0 ∧ ‖emb val - emb root‖ < 1 := by
  have nz : poly ≠ 0 := by intro zero; simp [zero] at unit
  by_contra! miss
  have prod_bound (roots : Multiset qbar) (subset : roots ≤ poly.roots) :
      1 ≤ ‖emb (roots.map (fun root => val - root)).prod‖ := by
    induction roots using Multiset.induction_on with
    | empty => simp
    | cons root rest ih =>
      have mem := Multiset.mem_of_le subset (Multiset.mem_cons_self root rest)
      have head := miss root ((mem_roots nz).mp mem)
      have tail := ih ((Multiset.le_cons_self rest root).trans subset)
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,norm_mul,map_sub]
      exact one_le_mul_of_one_le_of_one_le head tail
  rw [(IsAlgClosed.splits poly).eval_eq_prod_roots,map_mul,norm_mul,unit,one_mul] at small
  exact small.not_ge (prod_bound _ le_rfl)

lemma torsion_of_root {absc : qbar} (root : eval absc (WeierstrassCurve.ΨSq geometric ell) = 0) :
    ∃ ord : qbar, ∃ good : geometric.Nonsingular absc ord, ∃ vec : Vec ell,
      torsionPoint ell vec = Point.some absc ord good := by
  obtain ⟨vert,sq⟩ := IsAlgClosed.exists_pow_nat_eq (4 * (absc ^ 3 - 1387 * absc + 68046) + 1) (n := 2) (by decide)
  let ord := (vert - 1) / 2
  have good : geometric.Nonsingular absc ord := by
    have delta : WeierstrassCurve.Δ geometric ≠ 0 := by
      rw [geometric_eq_map,map_Δ,discriminant]
      norm_num
    apply (equation_iff_nonsingular_of_Δ_ne_zero delta).mp
    rw [equation_iff]
    simp [geometric,curve,model,toAffine,WeierstrassCurve.baseChange,WeierstrassCurve.map,ord]
    linear_combination sq / 4
  have tors := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
    ((WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero geometric good (ell : ℤ)).mp root)
  let pt : torsionSpace ell := ⟨_,tors⟩
  exact ⟨ord,good,(basisEquiv ell).symm pt,congrArg Subtype.val ((basisEquiv ell).apply_symm_apply pt)⟩

lemma lift_node_root (emb : EmbP prime) (away : prime.val ≠ ell) (val : ℤ)
    (root : eval (val : ResP prime) ((model.map (Int.castRingHom (ResP prime))).ΨSq ell) = 0) :
    ∃ absc ord : qbar, ∃ good : geometric.Nonsingular absc ord, ∃ vec : Vec ell,
      torsionPoint ell vec = Point.some absc ord good ∧ rho emb absc = (val : ResP prime) ∧ ‖emb absc‖ ≤ 1 := by
  rw [map_ΨSq,← show (Int.castRingHom (ResP prime)) val = (val : ResP prime) from rfl,
    eval_map_apply] at root
  let poly := WeierstrassCurve.ΨSq geometric (ell : ℤ)
  have unit : ‖emb poly.leadingCoeff‖ = 1 := by
    have nz : ((ell : ℤ) : qbar) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [show poly.leadingCoeff = ((ell : ℤ) : qbar) ^ 2 from WeierstrassCurve.leadingCoeff_ΨSq geometric nz,
      map_pow,map_intCast,norm_pow,int_norm_unit,one_pow]
    rw [Int.natAbs_natCast]
    exact fun dvd => away ((Nat.prime_dvd_prime_iff_eq prime.property hp.out).mp dvd)
  have small : ‖emb (eval (val : qbar) poly)‖ < 1 := by
    let result := eval val (model.ΨSq ell)
    have zero : IsLocalRing.residue (locIntegers prime) (result : locIntegers prime) = 0 := by
      rw [map_intCast]
      exact root
    have low := (small_residue _).mp zero
    unfold poly
    rw [geometric_eq_map,map_ΨSq,← show (Int.castRingHom qbar) val = (val : qbar) from rfl,eval_map_apply]
    change ‖emb (result : qbar)‖ < 1
    rw [map_intCast]
    simpa using low
  obtain ⟨absc,vanish,close⟩ := root_lift emb _ unit small
  obtain ⟨ord,good,vec,eq⟩ := torsion_of_root (ell := ell) vanish
  have hx : ‖emb absc‖ ≤ 1 := by
    have diff := ultra_sub (emb (val : qbar)) (emb (val : qbar) - emb absc)
    rw [sub_sub_cancel] at diff
    exact diff.trans (max_le (by rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ _) close.le)
  refine ⟨absc,ord,good,vec,eq,?_,hx⟩
  have smallDiff : ‖(((val : locIntegers prime) - smallLift emb absc : locIntegers prime) : Qpbar prime.val)‖ < 1 := by
    simpa [lift_eq emb hx] using close
  have zero := (small_residue _).mpr smallDiff
  rw [map_sub,map_intCast,sub_eq_zero] at zero
  exact zero.symm

def nodeX : ℤ := 1507504924319

lemma node_eval (bad : prime.val ∈ model.Δ.natAbs.primeFactors) :
    let absc := (nodeX : ResP prime)
    3 * absc ^ 2 - 1387 = 0 ∧ 4 * absc ^ 3 - 4 * 1387 * absc + 272185 = 0 ∧
    3 * absc ^ 4 - 6 * 1387 * absc ^ 2 + 3 * 272185 * absc - 1387 ^ 2 = 0 := by
  have cast (num : ℤ) (div : (-3527 * 518717629 : ℤ) ∣ num) : (num : ResP prime) = 0 := by
    have dd := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors bad)
    rw [discriminant] at dd
    obtain ⟨factor,eq⟩ := dd.trans div
    rw [eq,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero (ResP prime) prime.val,zero_mul]
  have fst := cast (3 * nodeX ^ 2 - 1387) (by decide +kernel)
  have snd := cast (4 * nodeX ^ 3 - 4 * 1387 * nodeX + 272185) (by decide +kernel)
  have third := cast (3 * nodeX ^ 4 - 6 * 1387 * nodeX ^ 2 + 3 * 272185 * nodeX - 1387 ^ 2) (by decide +kernel)
  push_cast at fst snd third
  exact ⟨fst,by linear_combination snd,by linear_combination third⟩

lemma division_node (bad : prime.val ∈ model.Δ.natAbs.primeFactors) :
    eval (nodeX : ResP prime) ((model.map (Int.castRingHom (ResP prime))).ΨSq ell) = 0 := by
  obtain ⟨_,two,three⟩ := node_eval bad
  apply division_at_node _ _ hp.out.two_le
  · simp [Ψ₂Sq,b₂,b₄,b₆,model,WeierstrassCurve.map]
    linear_combination two
  · simp [Ψ₃,b₂,b₄,b₆,b₈,model,WeierstrassCurve.map,eval_ofNat]
    linear_combination three

lemma singular_node (emb : EmbP prime) (bad : prime.val ∈ model.Δ.natAbs.primeFactors)
    {absc ord : qbar} (good : geometric.Nonsingular absc ord) (hx : ‖emb absc‖ ≤ 1)
    (same : rho emb absc = (nodeX : ResP prime)) : Point.some absc ord good ∉ smooth emb := by
  intro sm
  have lift : (locCurve emb).toAffine.Nonsingular (emb absc) (emb ord) :=
    (geometric.map_nonsingular emb.injective absc ord).mpr good
  have bound : locVal prime (emb absc) ≤ 1 := NNReal.coe_le_coe.mp hx
  have hy := valuation_y_le_one_of_valuation_x_le_one (locVal prime) lift.left bound
  change Point.mapAlong emb emb.injective (Point.some absc ord good) ∈
    (locCurve emb).toAffine.nonsingularReduction (locVal prime) at sm
  rw [Point.mapAlong_some] at sm
  have fst : smallLift emb absc = ⟨emb absc,(Valuation.mem_valuationSubring_iff _ _).mpr bound⟩ :=
    lift_unique emb rfl
  have snd : smallLift emb ord = ⟨emb ord,(Valuation.mem_valuationSubring_iff _ _).mpr hy⟩ :=
    lift_unique emb rfl
  have redGood : (locRed emb).toAffine.Nonsingular (rho emb absc) (rho emb ord) := by
    unfold rho
    rw [fst,snd]
    exact (some_mem_nonsingularReduction_iff (locVal prime) lift bound).mp sm
  rw [same,locRed_eq,nonsingular_iff,equation_iff] at redGood
  simp [red,toAffine,WeierstrassCurve.map,model,map_ofNat,← sub_eq_add_neg] at redGood
  obtain ⟨dx,vertical,_⟩ := node_eval bad
  have dy : (2 * rho emb ord + 1) ^ 2 = 0 := by linear_combination 4 * redGood.1 + vertical
  rcases redGood.2 with left | right
  · exact left dx.symm
  · exact right (by linear_combination sq_eq_zero_iff.mp dy)

theorem nodal_torsion (ell : ℕ) [Fact ell.Prime] : NodalTorsion ell := by
  intro place away bad
  let placeMap : EmbP place := (IsAlgClosed.lift (R := ℚ) (S := qbar) (M := Qpbar place.val)).toRingHom
  obtain ⟨absc,ord,good,vec,eq,same,hx⟩ := lift_node_root placeMap away nodeX (division_node bad)
  refine ⟨placeMap,vec,?_⟩
  rw [eq]
  exact singular_node placeMap bad good hx same

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
