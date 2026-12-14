import Conjectures.Goldbach.Ogp14SecondUnion14.TraceCount
import Conjectures.Goldbach.Ogp14SecondUnion14.Progressions

open Finset Filter FiniteLevel WeierstrassCurve
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def tooMuch (level prime : ℕ) : Prop :=
  ∃ proof : Fact prime.Prime, letI := proof
    ¬ smallTorsion (Pt model prime) level

def wild (level bound : ℕ) := (primesTo bound).filter (tooMuch level)

lemma wild_cover {base depth bound : ℕ} (large : 2 ≤ base ^ depth) :
    wild (base^depth) bound ⊆ nearTorsion base depth bound ∪
      farTorsion bound (base^(depth+2)) ∪ model.Δ.natAbs.primeFactors := by
  intro prime mem
  obtain ⟨inSet,proof,fail⟩ := mem_filter.mp mem
  let _ : Fact prime.Prime := proof
  by_cases disc : (red model prime).Δ = 0
  · rw [red,toAffine,map_Δ,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at disc
    apply mem_union_right
    exact Nat.mem_primeFactors.mpr ⟨proof.out,by simpa using Int.natAbs_dvd_natAbs.mpr disc,
      by rw [discriminant]; norm_num⟩
  apply mem_union_left
  change ¬ smallTorsion (Pt model prime) (base^depth) at fail
  unfold smallTorsion at fail
  push Not at fail
  obtain ⟨ell,hit,big⟩ := fail
  obtain ⟨factor,lo⟩ := mem_filter.mp hit
  have hell := Nat.prime_of_mem_primeFactors factor
  have trace := torsion_trace disc (mem_Icc.mp (mem_filter.mp inSet).1).2 hell (large.trans_lt lo) big
  rcases le_or_gt ell (base^(depth+2)) with small | high
  · exact mem_union_left _ (mem_biUnion.mpr ⟨ell,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,small⟩,hell⟩,
      mem_filter.mpr ⟨inSet,trace.1⟩⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨inSet,ell,high,trace⟩)

lemma far_estimate (depth : ℕ) {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ bound : ℕ in atTop,
      ((farTorsion bound (baseAt depth bound^(depth+2))).card : ℝ) ≤ eps * (primesTo bound).card := by
  filter_upwards [base_window depth, (base_growth depth).eventually (eventually_ge_atTop 1),
    small_power depth (by norm_num : (0 : ℝ) < 30) he] with bound win pos budget
  let base := baseAt depth bound
  have top : base^(depth+2) ≤ 2*base^(2*depth+2) := by
    have := Nat.pow_le_pow_right pos (by omega : depth+2 ≤ 2*depth+2)
    unfold base
    omega
  have sq : bound ≤ (base^(2*depth+2))^2 := by
    rw [← pow_mul,show (2*depth+2)*2 = 4*depth+4 by omega]; exact win.1
  refine (far_bound (by positivity) sq (by positivity) top).trans (le_trans ?_ budget)
  rw [div_le_iff₀ (by positivity),Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add]
  have one : (1 : ℝ) ≤ base := by exact_mod_cast pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) (by positivity)

theorem wild_estimate {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ depth : ℕ in atTop, ∀ᶠ bound : ℕ in atTop,
      ((wild (baseAt depth bound ^ depth) bound).card : ℝ) ≤ eps * (primesTo bound).card := by
  have tiny : 0 < eps / 3 := by positivity
  filter_upwards [eventually_ge_atTop 1,near_bound tiny] with depth hd near
  let bad := model.Δ.natAbs.primeFactors
  have finite := small_power depth (show (0 : ℝ) < bad.card + 1 by positivity) tiny
  filter_upwards [near,far_estimate depth tiny,finite,(base_growth depth).eventually (eventually_ge_atTop 2)]
    with bound small large exc two
  let base := baseAt depth bound
  have one : (1 : ℝ) ≤ base := by exact_mod_cast le_trans (by decide : 1 ≤ 2) two
  have extra : (bad.card : ℝ) ≤ eps / 3 * (primesTo bound).card :=
    (le_add_of_nonneg_right zero_le_one).trans ((le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (n := 4 * depth + 3) one)).trans exc)
  have hit : 2 ≤ base^depth := two.trans (Nat.le_self_pow (by omega : depth ≠ 0) _)
  have upper := (card_le_card (wild_cover (bound := bound) hit)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  refine (Nat.cast_le.mpr upper).trans ?_
  rw [Nat.cast_add,Nat.cast_add]
  unfold base
  unfold bad at extra
  linarith

def missing (base depth bound : ℕ) := (primesTo bound).filter fun prime =>
  ∃ proof : Fact prime.Prime, letI := proof
    ¬ ∃ ell ∈ band base 5 (depth / 10), ell ∣ Nat.card (Pt model prime)

def divisorEstimate : Prop := ∀ eps : ℝ, 0 < eps → ∀ᶠ depth : ℕ in atTop, ∀ᶠ bound : ℕ in atTop,
  ((missing (baseAt depth bound) depth bound).card : ℝ) ≤ eps * (primesTo bound).card

lemma irregular_cover {bound base depth : ℕ} (hb : 4 ≤ base) (upper : bound ≤ base^(4*depth+4)) :
    irregular (base^depth) bound ⊆ wild (base^depth) bound ∪ missing base depth bound := by
  intro prime mem
  obtain ⟨inSet,bad⟩ := mem_filter.mp mem
  let proof : Fact prime.Prime := ⟨(mem_filter.mp inSet).2⟩
  let _ : Fact prime.Prime := proof
  by_cases tors : smallTorsion (Pt model prime) (base^depth)
  · apply mem_union_right
    refine mem_filter.mpr ⟨inSet,proof,?_⟩
    rintro ⟨ell,hit,dvd⟩
    obtain ⟨size,hell⟩ := mem_filter.mp hit
    obtain ⟨lo,hi⟩ := mem_Ioc.mp size
    refine bad ⟨proof,tors,ell,Nat.mem_primeFactors.mpr ⟨hell,dvd,Nat.card_pos.ne'⟩,
      hi.trans (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
    have pos : 0 < base^(4*depth+4) := by positivity
    calc
      _ < 4 * base^(4*depth+4) := by omega
      _ ≤ base * base^(4*depth+4) := Nat.mul_le_mul_right _ hb
      _ = base^5 * (base^depth)^4 := by rw [← pow_succ',← pow_mul,← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ lo.le
  exact mem_union_left _ (mem_filter.mpr ⟨inSet,proof,tors⟩)

theorem orders_of_divisors (est : divisorEstimate) : orderEstimate := by
  intro eps he
  have half : 0 < eps / 2 := by positivity
  obtain ⟨depth,hd,wilds,absent⟩ := ((eventually_ge_atTop 25).and
    ((wild_estimate half).and (est _ half))).exists
  filter_upwards [wilds,absent,scale_level hd,cutoff_cost depth he,base_window depth,
    (base_growth depth).eventually (eventually_ge_atTop 4)] with bound few missingFew level cost win big
  refine ⟨baseAt depth bound ^ depth,level,
    (Nat.pow_le_pow_right (by omega) (by omega)).trans win.2.1,cost,?_⟩
  have sub := irregular_cover big win.1
  refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  linarith

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
