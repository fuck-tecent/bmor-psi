import Conjectures.Goldbach.FfsumGap.GapProfile

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/

namespace SuperPolyChar2.Gap
export SuperPolyChar2.Part64 (
  axisTwo_unit_card_le axisTwo_Iq_pos axisTwo_auxiliary_prime_finite axisTwo_auxiliary_prime_uniform
  axisTwoARows axisTwo_congruence_stable axisTwo_baseField_E_dvd axisTwo_A_baseField_row axisTwo_small_coprime_prime axisTwo_short_side_subset
  axisTwoWeight axisTwo_weight_agrees axisTwoMaskBudget axisTwo_mask_change axisTwoWError axisTwo_w_fixedM_compare
  axisTwoPairF axisTwoPairC axisTwo_pair_good_frozen
  axisTwoThickRows axisTwo_thick_rows_bound axisTwoPairBad axisTwo_pair_bad_card axisTwo_pair_markers
  axisTwoPairGated axisTwoPairLeaf axisTwoPairJoint axisTwo_pair_tag_period axisTwo_pair_class_to_gated axisTwo_pair_joint_identity axisTwo_pair_joint_envelope axisTwo_pair_good_joint axisTwo_pair_plain_joint
  axisTwoCross axisTwo_pair_uniform)
end SuperPolyChar2.Gap



/- Source Part64AxisTwoSourceReindex -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance AxisTwoSourceReindexfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem axisTwo_div_exact {D F : K[X]} (dm : D.Monic) (df : D∣F) :
    D*(F/ₘ D)=F := by
  have hh := modByMonic_add_div F D
  rwa [(modByMonic_eq_zero_iff_dvd dm).mpr df,zero_add] at hh

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem axisTwo_div_monic {D F : K[X]} (dm : D.Monic) (fm : F.Monic) (df : D∣F) :
    (F/ₘ D).Monic :=
  dm.of_mul_monic_left ((axisTwo_div_exact dm df).symm ▸ fm)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
def axisTwoBRows (M D H : K[X]) (b : ℕ) : Finset (MonicDegK K b) :=
  univ.filter fun B => D∣M*B.val+H ∧ prof (M*B.val)=prof H * bump K

set_option maxHeartbeats 4000000 in
theorem axisTwo_A_B_reindex {H : K[X]} {N e d : ℕ}
    (Mh : H.Monic) (Hn : H.natDegree=N+gapN)
    (D : MonicDegK K d) (M : MonicDegK K e) (hde : d+e ≤ N)
    {V : Type*} [AddCommMonoid V] (f : K[X]→K[X]→V) :
      (∑ B∈axisTwoBRows M.val D.val H (N+gapN-e),f ((M.val*B.val+H)/ₘ D.val) B.val) =
        ∑ A∈axisTwoARows M.val D.val H (N-d),f A.val ((D.val*A.val+H)/ₘ M.val) := by
  let bf (B : MonicDegK K (N+gapN-e)) := (M.val*B.val+H)/ₘ D.val
  let af (A : MonicDegK K (N-d)) := (D.val*A.val+H)/ₘ M.val
  have bm (B : MonicDegK K (N+gapN-e)) : (M.val*B.val).Monic := M.property.1.mul B.property.1
  have bd (B : MonicDegK K (N+gapN-e)) : (M.val*B.val).natDegree=N+gapN := by
    rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]
    omega
  have am (A : MonicDegK K (N-d)) : (D.val*A.val).Monic := D.property.1.mul A.property.1
  have ad (A : MonicDegK K (N-d)) : (D.val*A.val).natDegree=N := by
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]
    omega
  have A0 (B : MonicDegK K (N+gapN-e)) (hg : B∈axisTwoBRows M.val D.val H (N+gapN-e)) :
      (bf B).Monic ∧ (bf B).natDegree=N-d ∧ D.val*bf B=M.val*B.val+H := by
    obtain ⟨dv,tr⟩ := (mem_filter.mp hg).2
    obtain ⟨m,dg⟩ := (axisTwo_add_profile (bm B) Mh (bd B) Hn).mp tr
    exact ⟨axisTwo_div_monic D.property.1 m dv,
      (natDegree_divByMonic _ D.property.1).trans (by rw [dg,D.property.2]),
      axisTwo_div_exact D.property.1 dv⟩
  have B0 (A : MonicDegK K (N-d)) (hg : A∈axisTwoARows M.val D.val H (N-d)) :
      (af A).Monic ∧ (af A).natDegree=N+gapN-e ∧ M.val*af A=D.val*A.val+H := by
    have lower : (D.val*A.val).degree < H.degree := by
      rw [degree_eq_natDegree (am A).ne_zero,degree_eq_natDegree Mh.ne_zero,ad A,Hn]
      exact_mod_cast (show N < N+gapN by have := gap_pos; omega)
    have m := Mh.add_of_right lower
    have g : (D.val*A.val+H).natDegree=N+gapN :=
      (natDegree_add_eq_right_of_degree_lt lower).trans Hn
    have dv := (mem_filter.mp hg).2
    exact ⟨axisTwo_div_monic M.property.1 m dv,
      (natDegree_divByMonic _ M.property.1).trans (by rw [g,M.property.2]),
      axisTwo_div_exact M.property.1 dv⟩
  let Aof (B : MonicDegK K (N+gapN-e)) (hg : B∈axisTwoBRows M.val D.val H (N+gapN-e)) :
      MonicDegK K (N-d) := ⟨bf B,(A0 B hg).1,(A0 B hg).2.1⟩
  let Bof (A : MonicDegK K (N-d)) (hg : A∈axisTwoARows M.val D.val H (N-d)) :
      MonicDegK K (N+gapN-e) := ⟨af A,(B0 A hg).1,(B0 A hg).2.1⟩
  have mA (B : MonicDegK K (N+gapN-e)) (hB : B∈axisTwoBRows M.val D.val H (N+gapN-e)) :
      Aof B hB∈axisTwoARows M.val D.val H (N-d) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change M.val∣D.val*bf B+H
    rw [(A0 B hB).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact dvd_mul_right ..
  have mB (A : MonicDegK K (N-d)) (hA : A∈axisTwoARows M.val D.val H (N-d)) :
      Bof A hA∈axisTwoBRows M.val D.val H (N+gapN-e) := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · change D.val∣M.val*af A+H
      rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      exact dvd_mul_right ..
    · have eq := (axisTwo_add_profile (bm (Bof A hA)) Mh (bd (Bof A hA)) Hn).mpr
      apply eq
      change (M.val*af A+H).Monic ∧ (M.val*af A+H).natDegree=N
      rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      exact ⟨am A,ad A⟩
  have fe (B : MonicDegK K (N+gapN-e)) (hB : B∈axisTwoBRows M.val D.val H (N+gapN-e)) :
      af (Aof B hB)=B.val := by
    unfold af
    change (D.val*(bf B)+H)/ₘ M.val=B.val
    rw [(A0 B hB).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero,
      mul_divByMonic_cancel_left _ M.property.1]
  have ge (A : MonicDegK K (N-d)) (hA : A∈axisTwoARows M.val D.val H (N-d)) :
      bf (Bof A hA)=A.val := by
    unfold bf
    change (M.val*(af A)+H)/ₘ D.val=A.val
    rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero,
      mul_divByMonic_cancel_left _ D.property.1]
  refine sum_bij' Aof Bof mA mB (fun B hB => Subtype.ext (fe B hB))
    (fun A hA => Subtype.ext (ge A hA)) ?_
  intro B hB
  change f (bf B) B.val=f (bf B) (af (Aof B hB))
  rw [fe B hB]

end
end SuperPolyChar2.Gap


/- Source Part64BrunAxisTwoBBox -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
noncomputable local instance BrunAxisTwoBBoxfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance BrunAxisTwoBBoxfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
theorem axisTwo_trueB_box_sum {M : K[X]}
    (hM : M.Monic) (D : MonicDegK K d) (hc : IsCoprime M D.val) (hde : d+e≤N)
    {V : Type*} [AddCommMonoid V] (f : K[X]→V) :
    (∑ B∈axisTwoBRows M D.val H (N+gapN-e), f B.val) =
      ∑ Z : degreeLT K (N-e-d),
        f (axisTwoB D.val (axisTwoBStar M H D.val) (N-e-d)
          (prof H / prof M / prof D.val * bump K) Z.val) := by
  let a := N-e-d
  let b := axisTwoBStar M H D.val
  let τ := prof H * bump K / prof M
  let c := prof H / prof M / prof D.val * bump K
  let B (Z : degreeLT K a) := axisTwoB D.val b a c Z.val
  have hd : d+gapN≤N+gapN-e := by omega
  have ha : N+gapN-e-d-gapN=a := by dsimp only [a]; omega
  have hn : e+d+a+gapN=N+gapN := by dsimp only [a]; omega
  have hb : b.degree < (d:WithBot ℕ) := by
    have h := (axisTwo_B_star_spec (H:=H) D.property.1 hc).1
    rwa [degree_eq_natDegree D.property.1.ne_zero,D.property.2] at h
  let u : degreeLT K d := ⟨b,mem_degreeLT.mpr hb⟩
  have prof (Z : degreeLT K a) : (B Z).Monic ∧ (B Z).natDegree=N+gapN-e := by
    let Z' : degreeLT K (N+gapN-e-d-gapN) := ⟨Z.val,by rw [ha]; exact Z.property⟩
    have h := axisTwo_profile_from_box hd D u τ Z'
    have ht : τ/prof D.val=c := by simp only [τ,c,div_eq_mul_inv]; ac_rfl
    simp only [ha,ht,Z',u,axisTwoB,B] at h ⊢
    exact ⟨h.1,h.2.1⟩
  let F (Z : degreeLT K a) := (⟨B Z,prof Z⟩ : MonicDegK K (N+gapN-e))
  symm
  apply sum_bij (fun Z _ => F Z)
  · intro Z _
    refine mem_filter.mpr ⟨mem_univ _,(axisTwo_actual_B_class (H:=H) D hM hc hn (F Z)).mpr ?_⟩
    exact ⟨Z,rfl⟩
  · intro Z _ Y _ hZ
    have h := congrArg Subtype.val hZ
    change b+D.val*(axisTwoTop a c+Z.val)=b+D.val*(axisTwoTop a c+Y.val) at h
    exact Subtype.ext (add_left_cancel (mul_left_cancel₀ D.property.1.ne_zero (add_left_cancel h)))
  · intro G hG
    obtain ⟨Z,hZ⟩ := (axisTwo_actual_B_class (H:=H) D hM hc hn G).mp (mem_filter.mp hG).2
    exact ⟨Z,mem_univ _,Subtype.ext hZ.symm⟩
  · intro Z _
    rfl

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoBlocks -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance AxisTwoBlocksfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisTwoBlocksfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def axisTwoBReal (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : K[X] :=
  axisTwoB D (axisTwoBStar (s^2*Q) H D) a
    (prof H / (prof s ^ 2 * prof Q) / prof D * bump K) Z

set_option maxHeartbeats 4000000 in
def axisTwoAReal (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : K[X] :=
  ((s^2*Q)*axisTwoBReal s Q H D a Z+H)/ₘ D

set_option maxHeartbeats 4000000 in
def axisTwoBlockOuter (α : K[X] → ℂ) (s H D u : K[X]) (t : Profile K) (a : ℕ) (Z : K[X]) : ℂ :=
  let B := axisTwoB D (axisTwoBStar (s^2*u) H D) a
    (prof H / (prof s ^ 2 * t) / prof D * bump K) Z
  if IsCoprime B H then α B else 0

set_option maxHeartbeats 4000000 in
def axisTwoSignedRow (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : ℂ :=
  let M := s^2*Q
  let B := axisTwoBReal s Q H D a Z
  let A := axisTwoAReal s Q H D a Z
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    (if IsCoprime B H then α B else 0) *
      (β M * (muK A:ℂ) * tag D A * axisTwoWeight ρ r s Q H A)
  else 0

set_option maxHeartbeats 4000000 in
def axisTwoSignedQ (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q H D : K[X]) (a : ℕ) (Z π : K[X]) : ℂ :=
  let M := s^2*Q
  let A := axisTwoAReal s Q H D a Z
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    β M * (muK A:ℂ) * tag D A *
      (if π∣M*A*H then 0 else axisDivisorCount ρ M (axisD (π*Q) A)) /
        (compactWitnessDensity ρ M:ℂ)
  else 0

set_option maxHeartbeats 4000000 in
theorem axisTwo_signed_block_row {d b : ℕ} (ρ : Fin J → ℕ) (r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X]→K[X]→ℂ) (s H : K[X]) (a : ℕ) (Z : K[X])
    {D : MonicDegK K d} {u : degreeLT K d} {t : Profile K} {Q : MonicDegK K b}
    (hq : Q∈axisTwoClass D u t b) :
    axisTwoSignedRow ρ r α β tag s Q.val H D.val a Z =
      axisTwoBlockOuter α s H D.val u.val t a Z *
        ((∑ π∈monicIrredFinsetK K r,axisTwoSignedQ ρ β tag s Q.val H D.val a Z π)/(Iq K r:ℂ)) := by
  by_cases hg : Squarefree Q.val ∧ IsCoprime (s^2*Q.val) D.val ∧ IsCoprime (s^2*Q.val*D.val) H
  · obtain ⟨rQ,tQ⟩ := mem_filter.mp hq
    have B : axisTwoBReal s Q.val H D.val a Z =
        axisTwoB D.val (axisTwoBStar (s^2*u.val) H D.val) a
          (prof H / (prof s ^ 2 * t) / prof D.val * bump K) Z := by
      unfold axisTwoBReal axisTwoBStar
      rw [(compact_Q_class_lift rQ hg.2.1 H).2,tQ]
    simp only [axisTwoSignedRow,axisTwoSignedQ,ite_eq_left hg,axisTwoBlockOuter,B,axisTwoWeight]
    rw [←sum_div,←mul_sum]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · simp only [axisTwoSignedRow,axisTwoSignedQ,ite_eq_right hg,sum_const_zero,zero_div,mul_zero]

set_option maxHeartbeats 4000000 in
theorem axisTwo_signed_block_split {d b : ℕ} (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (s H : K[X]) (a : ℕ) (Z : K[X]) (D : MonicDegK K d) :
    (∑ Q : MonicDegK K b,axisTwoSignedRow ρ r α β tag s Q.val H D.val a Z) =
      ∑ u : degreeLT K d,∑ t : Profile K,∑ π ∈ monicIrredFinsetK K r,
        axisTwoBlockOuter α s H D.val u.val t a Z *
          (∑ Q∈axisTwoClass D u t b,axisTwoSignedQ ρ β tag s Q.val H D.val a Z π) /
          (Iq K r:ℂ) := by
  rw [←axisTwo_class_sum D]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  rw [←sum_div,←mul_sum,sum_comm]
  simp only [sum_div,mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  rw [axisTwo_signed_block_row ρ r α β tag s H a Z hQ,sum_div,mul_sum]
  simp only [mul_div_assoc]

set_option maxHeartbeats 4000000 in
abbrev AxisTwoBlockIndex (K : Type*) [Field K] (d a : ℕ) :=
  Σ b : ℕ, MonicDegK K b × MonicDegK K d × degreeLT K a × degreeLT K d × Profile K × K[X]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
def axisTwoBlocks (K : Type*) [Field K] [Fintype K] (S : Finset ℕ) (d a r : ℕ) :
    Finset (AxisTwoBlockIndex K d a) :=
  S.sigma fun _ => univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ monicIrredFinsetK K r

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
def axisTwoBlockWeight (K : Type*) [Field K] [Fintype K] (e d a r b : ℕ) : ℝ :=
  (qK K:ℝ)^(e-2*b-d-gapN) / ((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))

set_option maxHeartbeats 4000000 in
private theorem axisTwo_geom (q : ℝ) (hq : 2 ≤ q) (t : ℕ) :
    (∑ b∈range t,1/q^b) ≤ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ,←div_div]
    rw [←sum_div,pow_zero,div_one]
    have hp : 0 < q := by linarith
    have v := (div_le_one hp).mpr (ih.trans hq)
    linarith

set_option maxHeartbeats 4000000 in
theorem axisTwo_block_mass (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (S : Finset ℕ) (e d a r : ℕ) (hfit : ∀ b∈S,2*b+d+gapN ≤ e) (hr : 0 < r) :
    (∑ i∈axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) =
      (∑ b∈S,1/(qK K:ℝ)^b) ∧
      (∑ i∈axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) ≤ 2 := by
  have q0 : 0 < (qK K:ℝ) := qK_cast_pos
  have I0 : 0 < (Iq K r:ℝ) := axisTwo_Iq_pos hr
  have H : (∑ i∈axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) =
      ∑ b∈S,1/(qK K:ℝ)^b := by
    rw [axisTwoBlocks,sum_sigma]
    apply sum_congr rfl
    intro b hB
    dsimp only
    rw [sum_const]
    simp only [card_product,card_univ,card_monicDegK,card_degreeLTK,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
    have cK : (Fintype.card (Profile K):ℝ)=(qK K:ℝ)^gapN := by rw [card_profile,Nat.cast_pow]
    rw [cK]
    change ((qK K:ℝ)^b*((qK K:ℝ)^d*((qK K:ℝ)^a*((qK K:ℝ)^d*((qK K:ℝ)^gapN*(Iq K r:ℝ))))))*
      axisTwoBlockWeight K e d a r b = _
    unfold axisTwoBlockWeight
    rw [←mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),one_mul]
    have z := hfit b hB
    rw [show e+d+a=b+d+a+d+gapN+(e-2*b-d-gapN)+b by omega]
    simp only [pow_add,pow_one]
    ring
  refine ⟨H,H.trans_le ?_⟩
  have hsub : S ⊆ range (e+1) := fun b hb => mem_range.mpr (by have := hfit b hb;omega)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (axisTwo_geom (qK K:ℝ) (qK_cast_ge_two (K:=K)) (e+1))

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoOffdiagGeometry -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance AxisTwoOffdiagGeometryfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
theorem axisTwo_Top_translate (D b : K[X]) (a : ℕ) (t : Profile K) (Z : K[X]) :
    axisTwoB D b a (t*bump K) Z = (b+D*axisTwoTop a t)+D*(X^a+Z) := by
  unfold axisTwoB
  rw [axisTwo_top_bump]
  ring

omit [Fintype K] in

theorem axisTwo_A_intercept {M D H : K[X]} {e d a n : ℕ}
    (mm : M.Monic) (dm : D.Monic) (mh : H.Monic) (hc : IsCoprime M D)
    (me : M.natDegree=e) (dd : D.natDegree=d) (hn : H.natDegree=n)
    (sz : e+d+a+gapN=n) (Z : K[X]) :
    let b := axisTwoBStar M H D
    let t := prof H / prof M / prof D
    let B₀ := b+D*axisTwoTop a t
    let E := (M*B₀+H)/ₘ D
    let B := axisTwoB D b a (t*bump K) Z
    let A := (M*B+H)/ₘ D
    (D*E=M*B₀+H) ∧ E.degree < ((e+a:ℕ):WithBot ℕ) ∧
      A=M*(X^a+Z)+E := by
  intro b t B₀ E B A
  have h0 : D∣M*b+H := (axisTwo_B_star_spec dm hc).2
  have h1 : D∣M*B₀+H := by
    have dd' : D∣M*(D*axisTwoTop a t) :=
      (dvd_mul_right D (axisTwoTop a t)).trans (dvd_mul_left _ M)
    exact (dvd_add dd' h0).trans (dvd_of_eq (by unfold B₀;ring))
  have e1 : D*E=M*B₀+H := by
    have h := modByMonic_add_div (M*B₀+H) D
    rw [(modByMonic_eq_zero_iff_dvd dm).mpr h1,zero_add] at h
    exact h
  have hb : B=B₀+D*(X^a+Z) := axisTwo_Top_translate D b a t Z
  have h2 : D∣M*B+H := by
    rw [hb]
    have d0 : D∣M*(D*(X^a+Z)) :=
      (dvd_mul_right D (X^a+Z)).trans (dvd_mul_left _ M)
    exact (dvd_add d0 h1).trans (dvd_of_eq (by ring))
  have aE : D*A=M*B+H := by
    have h := modByMonic_add_div (M*B+H) D
    rw [(modByMonic_eq_zero_iff_dvd dm).mpr h2,zero_add] at h
    exact h
  have shift := axisTwo_adjusted_shift_low dm mm mh dd me hn sz
  have low : (H+(M*D)*axisTwoTop a t).degree < ((e+d+a:ℕ):WithBot ℕ) := by
    change (H+(M*D)*axisTwoTop a t).degree < ((n-gapN:ℕ):WithBot ℕ) at shift
    rwa [show n-gapN=e+d+a by omega] at shift
  have db : b.degree < (d:WithBot ℕ) := by
    have h := (axisTwo_B_star_spec (H:=H) dm hc).1
    rwa [degree_eq_natDegree dm.ne_zero,dd] at h
  have mb : (M*b).degree < ((e+d+a:ℕ):WithBot ℕ) := by
    rw [degree_mul,degree_eq_natDegree mm.ne_zero,me]
    have hg : ((e:ℕ):WithBot ℕ)+b.degree < (e:WithBot ℕ)+(d:WithBot ℕ) :=
      WithBot.add_lt_add_left (WithBot.coe_ne_bot) db
    exact hg.trans_le (by norm_cast; omega)
  have ED : E.degree < ((e+a:ℕ):WithBot ℕ) := by
    by_cases z : E=0
    · simp [z]
    have hde : (D*E).degree < ((e+d+a:ℕ):WithBot ℕ) := by
      rw [e1,show M*B₀+H = M*b+(H+(M*D)*axisTwoTop a t) by unfold B₀;ring]
      exact (degree_add_le ..).trans_lt (max_lt mb low)
    rw [degree_eq_natDegree (mul_ne_zero dm.ne_zero z),natDegree_mul dm.ne_zero z,dd] at hde
    rw [degree_eq_natDegree z]
    have dn : d+E.natDegree<e+d+a := by exact_mod_cast hde
    exact_mod_cast (show E.natDegree<e+a by omega)
  refine ⟨e1,ED,mul_left_cancel₀ dm.ne_zero ?_⟩
  rw [aE,hb]
  linear_combination -e1

export SuperPolyChar2.Part64 (axisTwo_cross_numerator axisTwoCollision axisTwo_collision_bound)
end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoCauchy -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
noncomputable local instance AxisTwoCauchyfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisTwoCauchyfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def axisTwoSignedW (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℂ :=
  (∑ b∈S, ∑ s : MonicDegK K b, ∑ D : MonicDegK K d,
    ∑ Z : degreeLT K a, ∑ Q : MonicDegK K (e-2*b),
      axisTwoSignedRow ρ r α β tag s.val Q.val H D.val a Z.val)/(qK K:ℂ)^(e+d+a)

set_option maxHeartbeats 4000000 in
def axisTwoBlockedOuter (α : K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℂ :=
  axisTwoBlockOuter α i.2.1.val H i.2.2.1.val i.2.2.2.2.1.val i.2.2.2.2.2.1 a
    i.2.2.2.1.val

set_option maxHeartbeats 4000000 in
def axisTwoBlockedInner (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℂ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  (∑ Q∈axisTwoClass D u c (e-2*i.1),axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π) /
    (qK K:ℂ)^(e-2*i.1-d-gapN)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem axisTwo_scale (K : Type*) [Field K] [Fintype K]
    (x y : ℂ) (e d a r b : ℕ) :
    x*y/(Iq K r:ℂ)/(qK K:ℂ)^(e+d+a) =
      (axisTwoBlockWeight K e d a r b:ℂ)*x*(y/(qK K:ℂ)^(e-2*b-d-gapN)) := by
  have hq : (qK K:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  have hqp := pow_ne_zero (e-2*b-d-gapN) hq
  unfold axisTwoBlockWeight
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  apply Eq.trans _ (show (qK K:ℂ)^(e-2*b-d-gapN)*((qK K:ℂ)^(e-2*b-d-gapN))⁻¹*
      (x*y*(Iq K r:ℂ)⁻¹*((qK K:ℂ)^(e+d+a))⁻¹) = _ by ring)
  rw [mul_inv_cancel₀ hqp,one_mul]

set_option maxHeartbeats 4000000 in
theorem axisTwo_block_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X]) :
    axisTwoSignedW ρ S d e a r α β tag H =
      ∑ i∈axisTwoBlocks K S d a r,
        (axisTwoBlockWeight K e d a r i.1:ℂ)*axisTwoBlockedOuter α H i*
          axisTwoBlockedInner ρ e β tag H i := by
  rw [axisTwoSignedW,axisTwoBlocks,sum_sigma,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun Z _ => ?_
  rw [axisTwo_signed_block_split,sum_div,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun π _ => ?_
  exact axisTwo_scale K _ _ e d a r b

set_option maxHeartbeats 4000000 in
private theorem axisTwo_cs {ι : Type*} (S : Finset ι) (w : ι→ℝ)
    (f g : ι→ℂ) (hw : ∀ i∈S,0 ≤ w i) {B : ℝ}
    (hf : ∀ i∈S,‖f i‖ ≤ B) (hm : (∑ i∈S,w i) ≤ 2) :
    ‖∑ i∈S,(w i:ℂ)*f i*g i‖^2 ≤ 2*B^2*∑ i∈S,w i*‖g i‖^2 := by
  have hcs : (∑ i∈S,‖(w i:ℂ)*f i*g i‖)^2 ≤
      (∑ i∈S,w i*‖f i‖^2)*∑ i∈S,w i*‖g i‖^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
    intro i hi
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    exact le_of_eq (by ring)
  have ha : (∑ i∈S,w i*‖f i‖^2) ≤ 2*B^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2) (hw i hi)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right ha
      (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))))

set_option maxHeartbeats 4000000 in
def axisTwoBlockDiag (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℝ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  (∑ Q∈axisTwoClass D u c (e-2*i.1), ‖axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π‖^2) /
    ((qK K:ℝ)^(e-2*i.1-d-gapN))^2

set_option maxHeartbeats 4000000 in
def axisTwoBlockCross (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℝ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  let C := axisTwoClass D u c (e-2*i.1)
  let f := fun Q : MonicDegK K (e-2*i.1) => axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π
  (∑ Q∈C,∑ Q'∈C.erase Q,(f Q*star (f Q')).re)/((qK K:ℝ)^(e-2*i.1-d-gapN))^2

set_option maxHeartbeats 4000000 in
private theorem axisTwo_norm_split {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι→ℂ) :
    ‖∑ i∈S,f i‖^2 = (∑ i∈S,‖f i‖^2)+∑ i∈S,∑ j∈S.erase i,(f i*star (f j)).re := by
  have hn (z : ℂ) : ‖z‖^2=(z*star z).re := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [hn,star_sum,sum_mul_sum,Complex.re_sum,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.re_sum,←sum_erase_add S _ hi,hn,add_comm]

set_option maxHeartbeats 4000000 in
theorem axisTwo_block_inner_sq (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) :
    ‖axisTwoBlockedInner ρ e β tag H i‖^2 =
      axisTwoBlockDiag ρ e β tag H i+axisTwoBlockCross ρ e β tag H i := by
  unfold axisTwoBlockedInner axisTwoBlockDiag axisTwoBlockCross
  dsimp only
  rw [norm_div,norm_pow,Complex.norm_natCast,div_pow,axisTwo_norm_split,add_div]

set_option maxHeartbeats 4000000 in
def axisTwoDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℝ :=
  ∑ i∈axisTwoBlocks K S d a r,
    axisTwoBlockWeight K e d a r i.1*axisTwoBlockDiag ρ e β tag H i

set_option maxHeartbeats 4000000 in
def axisTwoOffDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℝ :=
  ∑ i∈axisTwoBlocks K S d a r,
    axisTwoBlockWeight K e d a r i.1*axisTwoBlockCross ρ e β tag H i

set_option maxHeartbeats 4000000 in
theorem axisTwo_block_cauchy_split (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (ht : ∀ b∈S,2*b+d+gapN ≤ e) (hr : 0 < r)
    {B : ℝ} (hb : 0 ≤ B) (hα : ∀ P : K[X],‖α P‖ ≤ B) :
    ‖axisTwoSignedW ρ S d e a r α β tag H‖^2 ≤
      2*B^2*(axisTwoDiagonal ρ S e d a r β tag H+axisTwoOffDiagonal ρ S e d a r β tag H) := by
  rw [axisTwo_block_identity]
  have cap (i : AxisTwoBlockIndex K d a) : ‖axisTwoBlockedOuter α H i‖ ≤ B := by
    unfold axisTwoBlockedOuter axisTwoBlockOuter
    dsimp only
    split
    · exact hα _
    · rw [norm_zero]
      exact hb
  have ht' := axisTwo_cs (axisTwoBlocks K S d a r)
    (fun i => axisTwoBlockWeight K e d a r i.1) (axisTwoBlockedOuter α H)
    (axisTwoBlockedInner ρ e β tag H) (fun _ _ => by unfold axisTwoBlockWeight; positivity)
    (fun i _ => cap i)
    (axisTwo_block_mass K S e d a r ht hr).2
  refine ht'.trans_eq ?_
  simp only [axisTwo_block_inner_sq,mul_add,sum_add_distrib,axisTwoDiagonal,axisTwoOffDiagonal]

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoDiagonal -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
noncomputable local instance AxisTwoDiagonalfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoDiagonalfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
def axisTwoDiagSum (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H π : K[X]) : ℝ :=
  ∑ b∈S,∑ s : MonicDegK K b,∑ D : MonicDegK K d,∑ Z : degreeLT K a,
    ∑ Q : MonicDegK K (e-2*b),‖axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π‖^2

set_option maxHeartbeats 4000000 in
private theorem axisTwo_diag_scale (e d a r b : ℕ) (z : ℝ) :
    axisTwoBlockWeight K e d a r b*(z/((qK K:ℝ)^(e-2*b-d-gapN))^2) =
      (z/((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ)))*(1/(qK K:ℝ)^(e-2*b-d-gapN)) := by
  have q0 : (0:ℝ) < qK K := qK_cast_pos
  unfold axisTwoBlockWeight
  rw [div_mul_div_comm,sq,show ∀ x y : ℝ,x*(y*y)=y*(x*y) by intros;ring]
  rw [mul_div_mul_left _ _ (pow_pos q0 _).ne',div_mul_div_comm,mul_one]

set_option maxHeartbeats 4000000 in
theorem axisTwo_diagonal_reindex (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r L : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (hl : ∀ b∈S,L ≤ e-2*b-d-gapN) (hr : 0 < r) {C : ℝ}
    (hc : ∀ π∈monicIrredFinsetK K r,
      axisTwoDiagSum ρ S e d a β tag H π/(qK K:ℝ)^(e+d+a) ≤ C) :
    axisTwoDiagonal ρ S e d a r β tag H ≤ C/(qK K:ℝ)^L := by
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have I0 : 0 < (Iq K r:ℝ) := axisTwo_Iq_pos hr
  have s0 : (0:ℝ) < (qK K:ℝ)^L := by positivity
  have mass : (∑ π∈monicIrredFinsetK K r,
      axisTwoDiagSum ρ S e d a β tag H π/((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))) ≤ C := by
    simp only [←div_div,←sum_div]
    rw [sum_div]
    refine (div_le_iff₀ I0).mpr ?_
    refine (sum_le_sum hc).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    rfl
  refine le_trans ?_ (div_le_div_of_nonneg_right mass s0.le)
  rw [axisTwoDiagonal,axisTwoBlocks,sum_sigma]
  simp only [axisTwoDiagSum,sum_div]
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun b hb => ?_
  simp only [sum_product]
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun D _ => ?_
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun Z _ => ?_
  let f := fun (Q : MonicDegK K (e-2*b)) (π : K[X]) =>
    ‖axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π‖^2/
      ((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))/(qK K:ℝ)^L
  change _ ≤ ∑ π∈monicIrredFinsetK K r,∑ Q,f Q π
  have rf : (∑ π∈monicIrredFinsetK K r,∑ Q,f Q π) =
      ∑ Q,∑ π∈monicIrredFinsetK K r,f Q π := sum_comm
  rw [rf,←axisTwo_class_sum D]
  refine sum_le_sum fun u _ => sum_le_sum fun c _ => ?_
  have rc : (∑ Q∈axisTwoClass D u c (e-2*b),∑ π∈monicIrredFinsetK K r,f Q π) =
      ∑ π∈monicIrredFinsetK K r,∑ Q∈axisTwoClass D u c (e-2*b),f Q π := sum_comm
  rw [rc]
  refine sum_le_sum fun π _ => ?_
  unfold axisTwoBlockDiag
  dsimp only
  rw [axisTwo_diag_scale]
  simp only [sum_div,sum_mul]
  refine sum_le_sum fun Q _ => ?_
  unfold f
  rw [←div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) s0 (pow_le_pow_right₀ hq (hl b hb))

end
end SuperPolyChar2.Gap
