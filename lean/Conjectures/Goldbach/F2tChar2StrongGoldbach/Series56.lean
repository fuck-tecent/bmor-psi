import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series34
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series41
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series42
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series46
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series50
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series51
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series52

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisOuter. See entry for licenses and changes.
section Part63CompactAxisOuter
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part34 Part36b1b
open scoped Classical
noncomputable section
noncomputable local instance localFinite56x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite56x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d l a J k r m n t : ℕ} {h s Q M π : K[X]} {ρ : Fin J → ℕ}

set_option maxHeartbeats 4000000 in
private theorem compact_axis_pair_sum_le {ι : Type*} [DecidableEq ι] (R : Finset ι)
    (f : ι → ι → ℝ) {N B V : ℝ} (hN : 0 < N) (hR : (R.card:ℝ) = N)
    (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hf : ∀ i ∈ R, ∀ j ∈ R.erase i, f i j ≤ B) :
    (∑ i ∈ R, ∑ j ∈ R.erase i, f i j / (V*N)) ≤ N/V*B := by
  have hu : (∑ i ∈ R, ∑ j ∈ R.erase i, f i j) ≤ N * (N * B) := by
    have hlt (i) (hi : i ∈ R) : (∑ j ∈ R.erase i, f i j) ≤ N*B := by
      refine (sum_le_sum (hf i hi)).trans ?_
      rw [sum_const,nsmul_eq_mul,← hR]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset i R))) hB
    refine (sum_le_sum hlt).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hR]
  simp_rw [← sum_div]
  refine (div_le_div_of_nonneg_right hu (mul_nonneg hV hN.le)).trans_eq ?_
  rw [mul_comm V, mul_div_mul_left _ _ hN.ne',div_mul_eq_mul_div]

set_option maxHeartbeats 4000000 in
theorem compact_axis_outer_bound (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r k m : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hpair : ∀ b ∈ S, ∀ (s : MonicDegK K b) (M : MonicDegK K l)
      (u : degreeLT K l), ∀ π ∈ monicIrredFinsetK K r,
      ∀ Q₀ ∈ compactQClass M u (d-2*b), ∀ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (∑ U : MonicDegK K k,
          compactAxisCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U)
          ≤ (qK K:ℝ)^a * B) :
    compactAxisOffDiagonal ρ S d l a r k m β tag h ≤ 2 * B := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (compact_axis_block_mass K S d l a r ht hr).2 hB)
  rw [compactAxisOffDiagonal,compactAxisBlocks,sum_sigma,sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [sum_product,sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [sum_product,sum_mul]
  refine sum_le_sum fun M _ => ?_
  rw [sum_product]
  simp only [sum_product]
  have hb' := ht b hb
  have hQ (u : degreeLT K l) : ((compactQClass M u (d-2*b)).card:ℝ) =
        (qK K:ℝ)^(d-2*b-l) := by
    rw [compact_Q_class_card M u (by omega),Nat.cast_pow]
  rw [sum_const,card_univ,card_monicDegK,nsmul_eq_mul,Nat.cast_pow]
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun π hπ => ?_
  let R := compactQClass M u (d-2*b)
  let f := fun Q₀ Q₁ : MonicDegK K (d-2*b) =>
    ∑ U : MonicDegK K k, compactAxisCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U
  refine (compact_axis_pair_sum_le R f (pow_pos hq _) (hQ u)
    (mul_nonneg (pow_nonneg hq.le a) hB)
    (show 0 ≤ (qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) by positivity) (hpair b hb s M u π hπ)).trans_eq ?_
  unfold compactBlockWeight
  ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_frozen_norm_le (β : K[X] → ℂ) (U : MonicDegK K k)
    (hs : s.Monic) (hQ : Q.Monic) (hM : IsMonicOfDegree M l)
    (hπ : IsMonicOfDegree π r) (hh : h.degree < (n : WithBot ℕ))
    (hk : r+a = 2*k+1) (hr : r ≤ a+1) (hn : 4 ≤ n)
    (he : (s^2*Q).natDegree+l+a = n)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    ‖compactAxisFrozen ρ β s Q h M π a U‖ ≤ ‖β (s^2*Q)‖*(n:ℝ)^(3*J) := by
  have hd := ((hs.pow 2).mul hQ).ne_zero
  have hp := compact_axis_density_lower hd hn ρ (fun i =>
    ⟨(hρ i).1,(hρ i).2.1,(Nat.mul_le_mul_left _ (by omega : (s^2*Q).natDegree ≤ n)).trans
      (hρ i).2.2⟩)
  let p := compactWitnessDensity ρ (s^2*Q)
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpp : 1/p ≤ (n:ℝ)^(2*J) :=
    (div_le_iff₀ hp').mpr (by rw [mul_comm]; exact hp)
  unfold compactAxisFrozen
  dsimp only
  split
  · rename_i hgate
    have hhe : h.degree < (((s^2*Q).natDegree+l+a:ℕ):WithBot ℕ) := by rwa [he]
    have he' := (compact_axis_lift_stats ((hs.pow 2).mul hQ) hM hgate.2.1 hhe).2.2
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at he' he
    have hC := compact_axis_conductor_degree hs hQ hπ U hk he'
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
      div_eq_mul_one_div,show 3*J=J+2*J by omega,pow_add,← mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hpp (by positivity)
      (by positivity)
    split
    · rw [norm_zero]; positivity
    · exact compact_axis_divisor_mass hC (fun i => (hρ i).1)
        (fun _ => (Nat.div_le_self _ _).trans (by omega)) _
  · rw [norm_zero]; positivity

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem compact_axis_short_tag_norm {R : ℝ} {C : ℕ}
    (L : Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hM : compactDivisorMass M ≤ R) (hL : ∀ E ∈ L, compactDivisorMass E ≤ R)
    (hγ : ∀ E ∈ L, ‖γ M E‖ ≤ compactDivisorMass M^C * compactDivisorMass E^C) :
    (∑ E ∈ L, ‖γ M E‖) ≤ (L.card:ℝ) * R^(2*C) := by
  have hR := (compactDivisorMass_nonneg M).trans hM
  rw [Nat.mul_comm 2,pow_mul,sq,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun E hE => (hγ E hE).trans
    (mul_le_mul (pow_le_pow_left₀ (compactDivisorMass_nonneg _) hM _)
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hL E hE) _)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (pow_nonneg hR _))

set_option maxHeartbeats 4000000 in
theorem compact_axis_tau_envelope (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ f : K[X], f.Monic → f.natDegree ≤ n →
      compactDivisorMass f ≤ A*(qK K:ℝ)^(ε*(n:ℝ)) := by
  obtain ⟨A,hA,h⟩ := tauK_le_const_mul_rpow (K:=K) hε
  refine ⟨A,hA,?_⟩
  intro n f hf hd
  refine (h f hf).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  have hq : (2:ℝ) ≤ qK K := by exact_mod_cast (Fintype.one_lt_card : 2 ≤ qK K)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hd) hε.le)

end
end SuperPolyChar2.Part63

end Part63CompactAxisOuter

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisDiagonal. See entry for licenses and changes.
section Part63CompactAxisDiagonal
namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part34
open scoped Classical
noncomputable section
noncomputable local instance localFinite56x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite56x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d b l a J r k H n : ℕ} {ρ : Fin J → ℕ} {h s Q : K[X]}

set_option maxHeartbeats 4000000 in
def compactDiagMass (ρ : Fin J → ℕ) (l a r : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h s Q : K[X]) : ℝ :=
  ∑ M : MonicDegK K l, ∑ X : MonicDegK K a, ∑ π ∈ monicIrredFinsetK K r,
    ‖compactSignedQ ρ β tag s Q h M.val X.val π‖^2

set_option maxHeartbeats 4000000 in
private theorem compact_diag_point (ρ : Fin J → ℕ) (d r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (h : K[X]) (s : MonicDegK K b) (M : MonicDegK K l) (X : MonicDegK K a)
    (u : degreeLT K l) (π : K[X]) :
    compactBlockWeight K d l a r b *
      compactBlockDiag ρ d β tag h (l:=l) (a:=a) ⟨b,s,M,X,u,π⟩ =
      (∑ Q ∈ compactQClass M u (d-2*b),
          ‖compactSignedQ ρ β tag s.val Q.val h M.val X.val π‖^2) /
        ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l)) := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  unfold compactBlockWeight compactBlockDiag
  dsimp only
  rw [div_mul_div_comm, sq,show ∀ x y : ℝ, x * (y*y) = y * (x*y) by intros; ring]
  exact mul_div_mul_left _ _ (pow_pos hq _).ne'

set_option maxHeartbeats 4000000 in
private theorem compact_diag_fibre (ρ : Fin J → ℕ) (d l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) (s : MonicDegK K b) :
    (∑ M : MonicDegK K l, ∑ X : MonicDegK K a, ∑ u : degreeLT K l,
      ∑ π ∈ monicIrredFinsetK K r, compactBlockWeight K d l a r b *
        compactBlockDiag ρ d β tag h (l:=l) (a:=a) ⟨b,s,M,X,u,π⟩) =
      ∑ Q ∈ (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val),
        compactDiagMass ρ l a r β tag h s.val Q.val /
          ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l)) := by
  let w (M : MonicDegK K l) (X : MonicDegK K a) (Q : MonicDegK K (d-2*b)) (π : K[X]) :=
    ‖compactSignedQ ρ β tag s.val Q.val h M.val X.val π‖^2
  have hres (M : MonicDegK K l) (X : MonicDegK K a) :
      (∑ u : degreeLT K l, ∑ π ∈ monicIrredFinsetK K r,
        ∑ Q ∈ compactQClass M u (d-2*b), w M X Q π) =
      ∑ Q ∈ (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val),
        ∑ π ∈ monicIrredFinsetK K r, w M X Q π := by
    rw [sum_comm]
    simp_rw [fun π => compact_Q_class_sum M (fun Q => w M X Q π)]
    rw [sum_comm,sum_filter]
    refine sum_congr rfl fun Q _ => ?_
    by_cases hQ : Squarefree Q.val
    · rw [ite_eq_left hQ]
    · simp [w,compactSignedQ,hQ]
  simp_rw [compact_diag_point,← sum_div]
  refine congrArg (fun x : ℝ => x / _) ?_
  unfold compactDiagMass
  rw [sum_comm (s := (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val))
    (t := (univ : Finset (MonicDegK K l)))]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_comm (s := (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val))
    (t := (univ : Finset (MonicDegK K a)))]
  exact sum_congr rfl fun X _ => hres M X

set_option maxHeartbeats 4000000 in
theorem compact_axis_diag_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (hS : ∀ b ∈ S, 2*b ≤ d) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β tag h i) =
    ∑ D ∈ compactAxisKept K d S,
      compactDiagMass ρ l a r β tag h (sqPartK D.val) (sqfCoreK D.val) /
        ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*(sqPartK D.val).natDegree-l)) := by
  let f (s Q : K[X]) := compactDiagMass ρ l a r β tag h s Q /
    ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*s.natDegree-l))
  refine Eq.trans ?_ (compact_axis_square_sum (K:=K) S hS f).symm
  rw [compactAxisBlocks,sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun s _ => ?_
  simp only [sum_product,f,s.property.2]
  exact compact_diag_fibre ρ d l a r β tag h s

set_option maxHeartbeats 4000000 in
def compactDiagWeight (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (D _A M F : K[X]) : ℂ := β D * (muK F:ℂ) * tag M F

set_option maxHeartbeats 4000000 in
private theorem compact_diag_short (ρ : Fin J → ℕ) (l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h s Q : K[X]) :
    compactDiagMass ρ l a r β tag h s Q =
      ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X : MonicDegK K a, ∑ π ∈ monicIrredFinsetK K r,
        ‖compactSignedQ ρ β tag s Q h M X.val π‖^2 := by
  rw [compactDiagMass,compactShortSide,sum_filter,sum_image Subtype.val_injective.injOn]
  refine sum_congr rfl fun M _ => ?_
  by_cases hg : IsCoprime (s^2*Q) M.val ∧ IsCoprime (s^2*Q*M.val) h
  · rw [ite_eq_left hg]
  · simp [compactSignedQ,hg]

set_option maxHeartbeats 4000000 in
private theorem compact_diag_point_bound
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hρ : ∀ i, 0 < ρ i)
    (hL : s.natDegree+Q.natDegree+k ≤ n)
    (hp : 1 ≤ compactWitnessDensity ρ (s^2*Q) * (n:ℝ)^(2*J))
    {M : K[X]} (hM : M ∈ compactShortSide (s^2*Q) h l) (X : MonicDegK K a)
    {π : K[X]} (hπ : π ∈ monicIrredFinsetK K r) :
    ‖compactSignedQ ρ β tag s Q h M X.val π‖^2 ≤
      (n:ℝ)^(6*J) * ‖compactAxisLiftedWeight h (compactDiagWeight β tag) (s^2*Q) M X.val‖^2 := by
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := D*X.val+e
  let Z := axisDivisorCount ρ D (axisD (π*Q) F)
  let Y := compactAxisLiftedWeight h (compactDiagWeight β tag) D M X.val
  let p := compactWitnessDensity ρ D
  obtain ⟨hm,hc,_⟩ := compactShortSide_mem.mp hM
  obtain ⟨hπm,hπd,_⟩ := mem_monicIrredFinsetK.mp hπ
  have he := (compact_axis_lift_stats ((hs.pow 2).mul hQ) hm hc hh).2.2
  rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at he
  obtain ⟨hum,hud,_⟩ := axisD_monic_and_deg_of_odd_prod hπm X.property.1 (M:=k)
    (by rw [hπm.natDegree_mul X.property.1,hπd,X.property.2,hk])
  have hmono := compact_axis_conductor_degree hs hQ (show IsMonicOfDegree π r from ⟨hπd,hπm⟩)
    (⟨axisD π X.val,hum,hud⟩ : MonicDegK K k) hk he
  have hu : ‖Z‖ ≤ (n:ℝ)^J := by
    have hd := compact_axis_divisor_mass hmono hρ
      (fun _ => (Nat.div_le_self _ _).trans hL) D
    change ‖axisDivisorCount ρ D (longConductor π s Q e (axisD π X.val))‖ ≤ _ at hd
    rw [longConductor_eq_axisD] at hd
    exact hd
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpp : 1/p ≤ (n:ℝ)^(2*J) :=
    (div_le_iff₀ hp').mpr (by rw [mul_comm]; exact hp)
  have hc' : ‖compactSignedQ ρ β tag s Q h M X.val π‖ ≤ ‖Y‖ * (n:ℝ)^(3*J) := by
    unfold compactSignedQ
    dsimp only
    split
    · change ‖Y * (if π ∣ D*F*h then 0 else Z) / (p:ℂ)‖ ≤ _
      have hZ : ‖if π ∣ D*F*h then 0 else Z‖ ≤ (n:ℝ)^J := by
        split
        · rw [norm_zero]; positivity
        · exact hu
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
        div_eq_mul_one_div,show 3*J=J+2*J by omega,pow_add,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)) hpp
        (by positivity) (by positivity)
    · rw [norm_zero]; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) hc' 2).trans_eq ?_
  rw [mul_pow,← pow_mul,show 3*J*2 = 6*J by omega,mul_comm]

set_option maxHeartbeats 4000000 in
private theorem compact_axis_diag_mass_sq (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : Q.Monic) (hdeg : (s^2*Q).natDegree=d) (hh : h.degree < ((d+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hr : r ≤ a+1) (hn : 4 ≤ n) (he : d+l+a = n)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    compactDiagMass ρ l a r β tag h s Q ≤
      (Iq K r:ℝ) * (n:ℝ)^(6*J) *
        ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X : MonicDegK K a,
          ‖compactAxisLiftedWeight h (compactDiagWeight β tag) (s^2*Q) M X.val‖^2 := by
  have hL : s.natDegree+Q.natDegree+k ≤ n := by
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at hdeg
    omega
  have hp := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero hn ρ
    (fun i => ⟨(hρ i).1,(hρ i).2.1,(show 4*(s^2*Q).natDegree
      ≤ 4*n by omega).trans (hρ i).2.2⟩)
  have hh' : h.degree < (((s^2*Q).natDegree+l+a:ℕ) : WithBot ℕ) :=
    by rwa [hdeg]
  rw [compact_diag_short,mul_sum]
  refine sum_le_sum fun M hM => ?_
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  refine (sum_le_sum (s := monicIrredFinsetK K r)
    (fun π hπ => compact_diag_point_bound β tag hs hQ hh' hk (fun i => (hρ i).1)
      hL hp hM X hπ)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  rfl

set_option maxHeartbeats 4000000 in
theorem compact_axis_diag_mass_bound (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (D : MonicDegK K d) (hh : h.degree < ((d+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hr : r ≤ a+1) (hn : 4 ≤ n) (he : d+l+a = n)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    compactDiagMass ρ l a r β tag h (sqPartK D.val) (sqfCoreK D.val) ≤
      (Iq K r:ℝ) * (n:ℝ)^(6*J) *
        ∑ M ∈ compactShortSide D.val h l, ∑ X : MonicDegK K a,
          ‖compactAxisLiftedWeight h (compactDiagWeight β tag) D.val M X.val‖^2 := by
  obtain ⟨hs,hQ,_,hD⟩ := sqPartK_props D.property.1
  have hdeg : ((sqPartK D.val)^2*sqfCoreK D.val).natDegree = d := by
    rw [←hD,D.property.2]
  have hu := compact_axis_diag_mass_sq β tag hs hQ hdeg hh hk hr hn he hρ
  rw [← hD] at hu
  exact hu

set_option maxHeartbeats 4000000 in
private theorem compact_diag_div_bound {Y C Q I P T Z : ℝ}
    (hq : 0 < Q) (hi : 0 < I) (hp : 0 < P)
    (hY : 0 ≤ Y) (h : Y ≤ I*C*Z) (hle : P ≤ T) :
    Y / (Q*I*T) ≤ C*Z/(Q*P) := by
  refine (div_le_div_of_nonneg_left hY (by positivity)
    (mul_le_mul_of_nonneg_left hle (show 0 ≤ Q*I by positivity))).trans ?_
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

set_option maxHeartbeats 4000000 in
theorem compact_axis_diag_moment (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) (c : ℕ)
    (hh : h.degree < ((d+l+a:ℕ) : WithBot ℕ)) (hk : r+a = 2*k+1)
    (hr : 0 < r) (hr' : r ≤ a+1) (hn : 4 ≤ n) (he : d+l+a = n)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i)
    (hS : ∀ b ∈ S, 2*b+l+H ≤ d)
    (hw : ∀ D ∈ compactAxisKept K d S, ∀ A : MonicDegK K (l+a),
      ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖compactDiagWeight β tag D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β tag h i) ≤
      (n:ℝ)^(6*J) * ((n:ℝ)+1)^compactAxisLiftExponent c / (qK K:ℝ)^H := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hq' : 1 ≤ (qK K:ℝ) := by exact_mod_cast (show 1 ≤ qK K from Fintype.card_pos)
  have hi : 0 < (Iq K r:ℝ) := by
    have hl := Iq_lower_bound (K:=K) hr
    have hx : 0 < qK K ^ r := pow_pos Fintype.card_pos _
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 : Iq K r = 0 => by
      rw [h0,Nat.mul_zero,Nat.mul_zero] at hl; omega)
  have hbound (D) (hd : D ∈ compactAxisKept K d S) := compact_diag_div_bound
    (T := (qK K:ℝ)^(d-2*(sqPartK D.val).natDegree-l))
    (pow_pos hq (d+l+a)) hi (pow_pos hq H)
    (show 0 ≤ compactDiagMass ρ l a r β tag h (sqPartK D.val) (sqfCoreK D.val) by
      unfold compactDiagMass; positivity)
    (compact_axis_diag_mass_bound β tag D hh hk hr' hn he hρ)
    (pow_le_pow_right₀ hq' (by have := hS _ (mem_filter.mp hd).2; omega))
  rw [compact_axis_diag_identity _ _ _ _ _ _ _ _ _ (fun b hb => by have := hS b hb; omega)]
  refine (sum_le_sum hbound).trans ?_
  rw [← sum_div,← mul_sum]
  have hl := compact_axis_lift_second (compactAxisKept K d S) l a c
    (show h.degree < ((d+(l+a):ℕ) : WithBot ℕ) by rwa [← Nat.add_assoc]) (compactDiagWeight β tag) hw
  rw [← Nat.add_assoc,he] at hl
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (n:ℝ)^(6*J) by positivity)) (by positivity)).trans_eq ?_
  rw [he]
  field_simp

set_option maxHeartbeats 4000000 in
theorem compact_axis_diag_power (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) (c B : ℕ)
    (hJ : 0 < J) (hh : h.degree < (n:WithBot ℕ)) (hk : r+a = 2*k+1)
    (hr : 0 < r) (hr' : r ≤ a+1) (hz : 16*n/J ≤ r) (he : d+l+a = n)
    (hn : 2^(10+J+6*J+2*compactAxisLiftExponent c+B) ≤ n)
    (hρ : ∀ i, r < 2*(J*ρ i) ∧ 2*ρ i < r)
    (hS : ∀ b ∈ S, b ≤ (Nat.clog 2 n)^2) (hg : 3*(Nat.clog 2 n)^2+l ≤ d)
    (hw : ∀ D ∈ compactAxisKept K d S, ∀ A : MonicDegK K (l+a),
      ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖compactDiagWeight β tag D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β tag h i) ≤ 1/(n:ℝ)^B := by
  let u := Nat.clog 2 n
  let E := compactAxisLiftExponent c
  have hu : 10+J+6*J+2*E+B ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hn₁ : 2^(10+J) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 10+J ≤ 10+J+6*J+2*E+B by omega)).trans hn
  have hn₄ : 4 ≤ n := (show 4 ≤ 2^(10+J) from
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 10+J by omega)).trans hn₁
  have hsq : 8*u^2 ≤ r := compact_axis_square_cut hJ hn₁ le_rfl hz
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hpow : n ≤ qK K^u := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_left hq _)
  have hρ' (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i := by
    have hi := hρ i
    have h₁ : 2*(J*(2*u)) ≤ r := by
      rw [Nat.mul_left_comm J 2 u]
      have hb : J*u ≤ u^2 := by rw [sq]; exact Nat.mul_le_mul_right u (by omega)
      omega
    have h₂ := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (h₁.trans_lt hi.1))
    refine ⟨by omega,by omega,?_⟩
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < qK K by omega) h₂.le)
    rw [Nat.mul_comm 2,pow_mul]
    exact (Nat.mul_le_mul_right n hn₄).trans ((sq n).symm.le.trans (Nat.pow_le_pow_left hpow _))
  have hbound := compact_axis_diag_moment ρ S β tag h c (by rwa [he]) hk hr hr' hn₄ he hρ'
    (H:=u^2) (fun b hb => by have := hS b hb; unfold u; omega) hw
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn₄
  have hq' : 0 < (qK K:ℝ) := by exact_mod_cast (show 0 < qK K by omega)
  refine hbound.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hsmall : ((n:ℝ)+1)^E ≤ (n:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (n:ℝ)^(6*J) by positivity)) (show 0 ≤ (n:ℝ)^B by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  have htr : n^(6*J+2*E+B) ≤ qK K^(u^2) := by
    refine (Nat.pow_le_pow_left hpow _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast htr

open Part36b1b

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compact_diag_unsplit (C : ℕ) (β : K[X] → ℂ)
    (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    {D A M : K[X]} (hX : D*A ≠ 0) (hY : D*A+h ≠ 0)
    (hM : M ∈ monicDivisorsK (D*A+h))
    (hβ : ‖β D‖ ≤ compactDivisorMass D ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    ‖compactDiagWeight β (fun M F => ∑ E ∈ T M F, γ M E) D A M ((D*A+h) /ₘ M)‖ ≤
      (compactDivisorMass (D*A)*compactDivisorMass (D*A+h))^(2*C+2) := by
  let F := fun M : K[X] => (D*A+h) /ₘ M
  let f := fun M E : K[X] => β D * (muK (F M) : ℂ) * γ M E
  have hu : 1 ≤ compactDivisorMass A ^ C :=
    one_le_pow₀ (compactDivisorMass_one_le (right_ne_zero_of_mul hX))
  have hsum :
      compactDiagWeight β (fun M F => ∑ E ∈ T M F, γ M E) D A M ((D*A+h) /ₘ M) =
      ∑ M ∈ ({M} : Finset K[X]), ∑ E ∈ T M (F M), f M E := by
    rw [sum_singleton,compactDiagWeight,mul_sum]
  rw [hsum]
  refine compact_axis_inner_weight_le hX hY C {M} (fun M => T M (F M)) f
    (singleton_subset_iff.mpr hM) (fun M _ => hT M (F M)) ?_
  intro M _ E hE
  have hμ : ‖(muK (F M):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one (F M)
  have hb : ‖β D‖ * ‖(muK (F M):ℂ)‖ ≤ compactDivisorMass D ^ C * compactDivisorMass A ^ C :=
    ((mul_le_of_le_one_right (norm_nonneg _) hμ).trans hβ).trans
      (le_mul_of_one_le_right (pow_nonneg (compactDivisorMass_nonneg _) _) hu)
  unfold f
  rw [norm_mul,norm_mul]
  exact mul_le_mul hb (hγ _ _ _ hE) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
      (pow_nonneg (compactDivisorMass_nonneg _) _))

set_option maxHeartbeats 4000000 in
theorem compact_axis_diag_coupled (ρ : Fin J → ℕ) (S : Finset ℕ) (β : K[X] → ℂ)
    (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ) (h : K[X]) (C B : ℕ)
    (hJ : 0 < J) (hh : h.degree < (n:WithBot ℕ)) (hk : r+a = 2*k+1)
    (hr : 0 < r) (hr' : r ≤ a+1) (hz : 16*n/J ≤ r) (he : d+l+a = n)
    (hn : 2^(10+J+6*J+2*compactAxisLiftExponent (2*C+2)+B) ≤ n)
    (hρ : ∀ i, r < 2*(J*ρ i) ∧ 2*ρ i < r)
    (hS : ∀ b ∈ S, b ≤ (Nat.clog 2 n)^2) (hg : 3*(Nat.clog 2 n)^2+l ≤ d)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β (fun M F => ∑ E ∈ T M F, γ M E) h i) ≤ 1/(n:ℝ)^B := by
  refine compact_axis_diag_power ρ S β _ h (2*C+2) B hJ hh hk hr hr' hz he hn hρ hS hg ?_
  intro D _ A M hM
  have hX := D.property.1.mul A.property.1
  have hdeg : (D.val*A.val).natDegree = n := by
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,← Nat.add_assoc,he]
  have hy := hX.add_of_left
    (show h.degree < (D.val*A.val).degree by rwa [degree_eq_natDegree hX.ne_zero,hdeg])
  exact compact_diag_unsplit C β T γ hX.ne_zero hy.ne_zero (mem_filter.mp hM).1 (hβ D) hT hγ

end
end SuperPolyChar2.Part63

end Part63CompactAxisDiagonal

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisCross. See entry for licenses and changes.
section Part63CompactAxisCross
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part36b1b
open scoped Classical
noncomputable section
noncomputable local instance localFinite56x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}

set_option maxHeartbeats 4000000 in
def compactAxisSignedCross (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) : ℝ :=
  ∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
    compactBlockCross ρ d β tag h i

set_option maxHeartbeats 4000000 in
private theorem compact_cross_pay {B p : ℕ} {n D X : ℝ}
    (hn : 0 < n) (z w : ℂ)
    (hzw : ‖z-w‖ * n^(B+1) ≤ 1)
    (hw : ‖w‖^2 ≤ 2*(n^p)^2*(D+X))
    (hd : D ≤ 1/n^(2*(B+p)+2)) :
    (‖z‖ * n^B)^2 ≤ 6/n^2 + 4*n^(2*(B+p))*X := by
  have he : ‖z-w‖^2*(n^B)^2 ≤ 1/n^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_pow,← mul_pow,mul_assoc,← pow_succ]
    exact (pow_le_pow_left₀ (by positivity) hzw 2).trans_eq (one_pow _)
  have hdiag : n^(2*(B+p))*D ≤ 1/n^2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity),pow_add] at hd
    rwa [mul_comm (n^(2*(B+p))),mul_assoc]
  have h₁ : ‖z‖^2 ≤ 2*‖z-w‖^2+2*‖w‖^2 := by
    have htri : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
      simpa using norm_add_le (z-w) w
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [h₁,sq_nonneg (‖z-w‖-‖w‖)]
  have hpow : n^(2*(B+p)) = (n^B)^2*(n^p)^2 := by
    rw [Nat.mul_comm 2,pow_mul,pow_add,mul_pow]
  calc
    (‖z‖*n^B)^2 = ‖z‖^2*(n^B)^2 := mul_pow _ _ _
    _ ≤ (2*‖z-w‖^2+2*(2*(n^p)^2*(D+X)))*(n^B)^2 :=
      mul_le_mul_of_nonneg_right (h₁.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hw (by norm_num)))) (sq_nonneg _)
    _ = 2*(‖z-w‖^2*(n^B)^2)+4*(n^(2*(B+p))*D)+4*n^(2*(B+p))*X := by
      rw [hpow]
      ring
    _ ≤ 2*(1/n^2)+4*(1/n^2)+4*n^(2*(B+p))*X :=
      (add_le_add) (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
        (mul_le_mul_of_nonneg_left hdiag (by norm_num))) le_rfl
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_signed_cross_sufficient {B p : ℕ} {n X : ℝ} (hn : 4 ≤ n) (z : ℂ)
    (hz : (‖z‖ * n^B)^2 ≤ 6/n^2 + 4*n^(2*(B+p))*X)
    (hX : X ≤ 1/n^(2*(B+p)+2)) : ‖z‖ * n^B ≤ 1 := by
  have hn' : 0 < n := by linarith
  have hcross : n^(2*(B+p))*X ≤ 1/n^2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity),pow_add] at hX
    rwa [mul_comm (n^(2*(B+p))),mul_assoc]
  refine le_of_sq_le_sq (hz.trans ?_) zero_le_one
  rw [one_pow,mul_assoc]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcross (by norm_num))).trans ?_
  rw [← mul_div_assoc,← add_div,div_le_iff₀ (by positivity)]
  nlinarith

set_option maxHeartbeats 4000000 in
theorem compact_axis_offdiagonal_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
    ∀ (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M F, T M F ⊆ monicDivisorsK F) →
    (∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let p := compactAxisAlphaCut (B+1+1) (2*C+2) C
    let tag := compactAxisTag T γ
    let L := compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
          (compactAxisCoupled h α β tag) / (qK K:ℂ)^n
    let X := compactAxisSignedCross ρ S d l (n-d-l) r β tag h
    (‖L‖ * (n:ℝ)^B)^2 ≤ 6/(n:ℝ)^2 + 4*(n:ℝ)^(2*(B+p))*X ∧
      (X ≤ 1/(n:ℝ)^(2*(B+p)+2) → ‖L‖ * (n:ℝ)^B ≤ 1) := by
  let p := compactAxisAlphaCut (B+1+1) (2*C+2) C
  let A := 2*(B+p)+2
  obtain ⟨N,hN⟩ := compact_axis_coupled_uniform K hJ C (B+1)
  let N' := 2^(10+J+6*J+2*compactAxisLiftExponent (2*C+2)+A)
  refine ⟨max N (max N' 4),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂₃⟩ := max_le_iff.mp hn
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂₃
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,hW⟩ := hN n h₁ d l v
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) l).trans hl) hd hv
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hne hh α β T γ hα hβ hT hγ S p' tag L X
  let ρ := witnessDegree J (d+r+v)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast h₃
  have hn0 : (0:ℝ) < n := (by norm_num : (0:ℝ) < 4).trans_le hn'
  have hp : 0 < r := (Nat.zero_le _).trans_lt ((hgap ⟨0,hJ⟩).2.2.2)
  have hρ (i : Fin J) : r < 2*(J*ρ i) ∧ 2*ρ i < r := by
    obtain ⟨_,H,_,H'⟩ := hgap i
    exact ⟨((Nat.le_add_left r d).trans (Nat.le_add_right _ v)).trans_lt H,H'⟩
  have hS (b) (hb : b ∈ S) : b ≤ (Nat.clog 2 n)^2 :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hdiag := compact_axis_diag_coupled ρ S β T γ h C A hJ hh hk hp
    ((Nat.le_add_right r (2*m)).trans_eq hrm) hr ha h₂ hρ hS hl hβ hT hγ
  let α' := compactAxisAlphaClip n p α
  let Y := compactSignedW ρ S d l (n-d-l) r α' β tag h
  have herr : ‖L-Y‖ * (n:ℝ)^(B+1) ≤ 1 := hW h hne hh α β T γ hα hβ hT hγ
  have hw := compact_axis_block_cauchy_split ρ S d l (n-d-l) r α' β tag h
    (fun _ hb => (mem_filter.mp hb).2) hp (pow_nonneg hn0.le p)
    (fun j _ => (compact_axis_clip_norm n p α j).2)
  have H : (‖L‖ * (n:ℝ)^B)^2 ≤ 6/(n:ℝ)^2 + 4*(n:ℝ)^(2*(B+p))*X :=
    compact_cross_pay (B:=B) (p:=p) (X:=X) (D:=∑ i ∈ compactAxisBlocks K S l (n-d-l) r,
      compactBlockWeight K d l (n-d-l) r i.1 * compactBlockDiag ρ d β tag h i) hn0 L Y herr hw hdiag
  exact ⟨H,compact_axis_signed_cross_sufficient (B:=B) (p:=p) (X:=X) hn' L H⟩

end
end SuperPolyChar2.Part63

end Part63CompactAxisCross

-- Adapted for this bundle from SuperPolyChar2.Part64HayesTraceAP. See entry for licenses and changes.
section Part64HayesTraceAP
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part46l4 Part46l5 Part47e Part53HayesUnits Part53RaySeries
open Part53RayPolynomial Part53RayEuler Part53RayPrime Part53AdditiveVaughanArithmetic Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite56x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite56x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

variable {M A : K[X]} {r : ℕ}

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem traceRay_principal_error (hm : M.Monic) (hr : 0< r) :
    ‖(rayWeight M 1 (1 : Ray M 1 →* ℂ)).trace r - (qK K:ℂ)^r‖ ≤ M.natDegree := by
  have hmass : (∑ F∈ monics K r,(mangoldt F:ℂ)) = (qK K:ℂ)^r := by
    exact_mod_cast mangoldt_monic_total (K:=K) hr
  rw [← hmass, monicWeight_trace_mangoldt, ← sum_sub_distrib]
  have he :
      (∑ F∈ monics K r, ((mangoldt F:ℂ)*valueOnMonics (rayWeight M 1 1) F-(mangoldt F:ℂ))) =
        -(∑ F∈ monics K r, if IsCoprime F M then 0 else (mangoldt F:ℂ)*1) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro F hF
    rw [valueOnMonics, dite_eq_left (mem_monic_layer.mp hF).1]
    change ((mangoldt F:ℂ)*rayValue M 1 1 F (mem_monic_layer.mp hF).1-(mangoldt F:ℂ)) = _
    rw [Part53RayPrincipal.value_one]
    by_cases hc : IsCoprime F M <;> simp [hc]
  rw [he, norm_neg]
  exact mangoldt_nonunit_phase_bound hm.ne_zero r (fun _ => 1) (fun _ => by simp)

set_option maxHeartbeats 4000000 in
theorem traceRay_nonprincipal (hm : M.Monic) (χ : Ray M 1 →* ℂ)
    (hχ : ∃ g, χ g ≠ 1) (hr : 0< r) :
    ‖(rayWeight M 1 χ).trace r‖ ≤ (M.natDegree:ℝ)*(Real.sqrt (qK K))^r := by
  simpa only [Nat.cast_one, add_sub_cancel_right] using
    (hayesSqrtRoots_charTwo K).trace_bound hm χ hχ hr

set_option maxHeartbeats 4000000 in
theorem trace_mangoldt_AP (hm : M.Monic) (ha : IsCoprime A M) (hr : 0< r) (a : K) :
    |(∑ F∈ traceStratum K r a, if M∣F-A then (mangoldt F:ℝ) else 0) -
      (qK K:ℝ)^(r-1) / (residueUnitCount M:ℝ)| ≤
      (M.natDegree:ℝ)*(Real.sqrt (qK K))^r := by
  let : Fintype (AdjoinRoot M) := residueFintype hm
  let : Fintype (Trunc K 1) := residueFintype ((monic_X (R:=K)).pow _)
  let : Fintype (Ray M 1) := Fintype.ofFinite _
  let C := MulChar (Ray M 1) ℂ
  let : Fintype C := Fintype.ofFinite _
  let u : Ray M 1 := ⟨((Part46l4.unit_mk_iff M A).mpr ha).unit,traceUnit a⟩
  let N := Nat.card (Ray M 1)ˣ
  let P₀ := (qK K:ℂ)^r
  let B : ℝ := (M.natDegree:ℝ)*(Real.sqrt (qK K))^r
  let L : ℝ := ∑ F∈ traceStratum K r a, if M∣F-A then (mangoldt F:ℝ) else 0
  let w (χ : C) : ℂ := χ u⁻¹
  let T (χ : C) : ℂ := (rayWeight M 1 χ.toMonoidHom).trace r
  let R (χ : C) : ℂ := T χ - if χ=1 then P₀ else 0
  have hT (χ : C) : T χ =
      ∑ F : MonicDegK K r, (mangoldt F.val:ℂ)*((point M 1 r F).elim 0 χ) := by
    dsimp only [T]
    rw [monicWeight_trace_mangoldt, monics, sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro F _
    rw [valueOnMonics, dite_eq_left F.prop.1]
    change (mangoldt F.val:ℂ)*(point M 1 F.val.natDegree ⟨F.val,F.prop.1,rfl⟩).elim 0 χ =
      (mangoldt F.val:ℂ)*(point M 1 r F).elim 0 χ
    rcases F with ⟨_,_,rfl⟩
    rfl
  have orth (F : MonicDegK K r) :
      (∑ χ : C, w χ*((point M 1 r F).elim 0 χ)) =
        if point M 1 r F=some u then (N:ℂ) else 0 := by
    cases eq : point M 1 r F with
    | none => simp
    | some g =>
      simp only [Option.elim_some, Option.some.injEq, w, ← map_mul]
      rw [Part46l4.orthogonal, inv_mul_eq_one]
      by_cases h : u=g
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hsum : (∑ χ : C, w χ*T χ) = (N:ℂ)*(L:ℂ) := by
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ F : MonicDegK K r, (mangoldt F.val:ℂ)*
          (∑ χ : C, w χ*((point M 1 r F).elim 0 χ)) := by
            apply sum_congr rfl
            intro F _
            rw [mul_sum]
            apply sum_congr rfl
            intro χ _
            ring
      _ = _ := by
        simp_rw [orth]
        dsimp only [u]
        simp_rw [trace_ray_point_iff ha]
        dsimp only [L]
        rw [traceStratum, sum_filter, Complex.ofReal_sum, monics,
          sum_image Subtype.val_injective.injOn, mul_sum]
        apply sum_congr rfl
        intro F _
        by_cases hF : coeffTrace F.val=a <;> by_cases hmod : M∣F.val-A <;>
          simp [hF,hmod,mul_comm]
  have hw (χ : C) : ‖w χ‖=1 := by
    dsimp only [w]
    have hp : χ u⁻¹ ^ Fintype.card (Ray M 1) = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one hp Fintype.card_pos.ne'
  have hone : (1:C).toMonoidHom = (1 : Ray M 1 →* ℂ) := by
    ext g
    exact MulChar.one_apply ⟨⟨g,g⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩,rfl⟩
  have hbase : ‖T 1 - P₀‖ ≤ (M.natDegree:ℝ) := by
    dsimp only [T, P₀]
    rw [hone]
    exact traceRay_principal_error hm hr
  have sq1 : 1 ≤ Real.sqrt (qK K) :=
    Real.one_le_sqrt.mpr (by linarith [qK_cast_ge_two (K:=K)])
  have hR (χ : C) : ‖R χ‖ ≤ B := by
    by_cases hχ : χ=1
    · subst χ
      dsimp only [R]
      rw [ite_eq_left rfl]
      exact hbase.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ sq1))
    · dsimp only [R]
      rw [ite_eq_right hχ, sub_zero]
      apply traceRay_nonprincipal hm _ _ hr
      by_contra! hn
      apply hχ (MulChar.eq_one_iff.mpr (fun x => hn x.val))
  have hprin : (∑ χ : C, w χ*(if χ=1 then P₀ else 0))=P₀ := by
    rw [sum_eq_single 1]
    · rw [ite_eq_left rfl, show w 1=1 from
        MulChar.one_apply ⟨⟨u⁻¹,u,inv_mul_cancel _,mul_inv_cancel _⟩,rfl⟩,one_mul]
    · intro χ _ hχ
      rw [ite_eq_right hχ,mul_zero]
    · simp
  have he : (∑ χ : C, w χ*R χ) = (N:ℂ)*(L:ℂ)-P₀ := by
    simp only [R, mul_sub, sum_sub_distrib, hsum, hprin]
  have hc : Fintype.card C=N := by
    rw [← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (Ray M 1) ℂ
  have hnorm : ‖(N:ℂ)*(L:ℂ)-P₀‖≤(N:ℝ)*B := by
    rw [← he]
    calc
      _ ≤ ∑ χ : C, ‖w χ*R χ‖ := norm_sum_le ..
      _ ≤ ∑ _χ : C, B := sum_le_sum fun χ _ => by rw [norm_mul,hw,one_mul]; exact hR χ
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,hc]
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.card_pos (α:=(Ray M 1)ˣ)
  have hNz : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have facN : N = (qK K)*(residueUnitCount M) := by
    let e : (Ray M 1)ˣ ≃ Ray M 1 :=
      ⟨Units.val,fun g => ⟨g,g⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩,
        fun _ => Units.ext rfl,fun _ => rfl⟩
    dsimp only [N]
    rw [Nat.card_congr e]
    change Nat.card ((AdjoinRoot M)ˣ × oneUnits (K:=K) 1) = _
    rw [Nat.card_prod,wild_top_card,pow_one,Nat.card_eq_fintype_card (α:=K),
      residue_unit_count_eq_card_units hm,mul_comm]; rfl
  have fac : P₀ = (N:ℂ)*((qK K:ℂ)^(r-1)/(residueUnitCount M:ℂ)) := by
    dsimp only [P₀]
    rw [facN,Nat.cast_mul]
    have hu : (residueUnitCount M:ℂ)≠0 := by
      intro h
      exact hNz (by rw [facN,Nat.cast_mul,h,mul_zero])
    calc
      _ = (qK K:ℂ)*(qK K:ℂ)^(r-1) := by rw [← pow_succ', show r-1+1=r by omega]
      _ = _ := by field_simp [hu]
  rw [fac, ← mul_sub, norm_mul,Complex.norm_natCast] at hnorm
  have H := le_of_mul_le_mul_left hnorm hN
  change ‖L-(qK K:ℝ)^(r-1)/(residueUnitCount M:ℝ)‖ ≤ B
  rw [← Complex.norm_real]
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast] using H

set_option maxHeartbeats 4000000 in
theorem trace_mangoldt_AP_gated {H : K[X]} (hH : H≠0) (hm : M.Monic)
    (ha : IsCoprime A M) (hr : 0< r) (a : K) :
    |(∑ F∈ traceStratum K r a, if IsCoprime H F ∧ M∣F-A then (mangoldt F:ℝ) else 0) -
      (qK K:ℝ)^(r-1)/(residueUnitCount M:ℝ)| ≤
      (M.natDegree:ℝ)*(Real.sqrt (qK K))^r + H.natDegree := by
  let L := ∑ F∈ traceStratum K r a, if M∣F-A then (mangoldt F:ℝ) else 0
  let G := ∑ F∈ traceStratum K r a, if IsCoprime H F ∧ M∣F-A then (mangoldt F:ℝ) else 0
  let f (F : K[X]) : ℂ := if M∣F-A ∧ coeffTrace F=a then 1 else 0
  have eq :
      ((L-G:ℝ):ℂ) =
        ∑ F∈ monics K r, if IsCoprime F H then 0 else (mangoldt F:ℂ)*f F := by
    dsimp only [L,G]
    rw [← sum_sub_distrib,traceStratum,sum_filter,Complex.ofReal_sum]
    apply sum_congr rfl
    intro F _
    rw [show IsCoprime H F ↔ IsCoprime F H from isCoprime_comm]
    by_cases h : IsCoprime F H <;> by_cases e : M∣F-A <;>
      by_cases t : coeffTrace F=a <;> simp [h,e,t,f]
  have h := mangoldt_nonunit_phase_bound hH r f (fun F => by dsimp only [f]; split <;> simp)
  rw [← eq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
  change |G-(qK K:ℝ)^(r-1)/(residueUnitCount M:ℝ)| ≤ _
  exact (abs_sub_le _ L _).trans ((add_le_add h (trace_mangoldt_AP hm ha hr a)).trans_eq (add_comm _ _))

end
end SuperPolyChar2.Part64

end Part64HayesTraceAP

-- Adapted for this bundle from SuperPolyChar2.Part64HayesTraceCh2. See entry for licenses and changes.
section Part64HayesTraceCh2
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part46f Part46h1 Part46l5 Part47e Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem reflected_coprime {H F : K[X]} :
    IsCoprime H (F+H) ↔ IsCoprime H F := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a+b,b,by linear_combination h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a-b,b,by linear_combination h⟩

set_option maxHeartbeats 4000000 in
theorem trace_ch2_reflected_AP {n : ℕ} (hn : 0< n) {H D : K[X]} (hH : H.Monic)
    (dH : H.natDegree=n) (hD : D.Monic) (hc : IsCoprime D H) :
    |(∑ F∈ monics K (n-1), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) -
      (qK K:ℝ)^(n-1)/(residueUnitCount D:ℝ)| ≤
      (D.natDegree:ℝ)*(Real.sqrt (qK K))^n + H.natDegree := by
  let f (G : K[X]) : ℝ := if IsCoprime H G ∧ D∣G-H then (mangoldt G:ℝ) else 0
  have eq :
      (∑ F∈ monics K (n-1), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) =
      ∑ F∈ monics K (n-1), f (F+H) := by
    apply sum_congr rfl
    intro F _
    unfold f
    rw [reflected_coprime, add_sub_cancel_right]
  rw [eq, trace_reflect_add_sum hn hH dH f]
  exact trace_mangoldt_AP_gated hH.ne_zero hD hc.symm hn (coeffTrace H-1)

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem trace_ch2_reflected_nonunit {n : ℕ} {H D : K[X]} (hc : ¬ IsCoprime D H) :
    (∑ F∈ monics K (n-1), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) = 0 := by
  apply sum_eq_zero
  intro F _
  rw [ite_eq_right]
  exact fun h => hc (h.1.of_isCoprime_of_dvd_right h.2).symm

end
end SuperPolyChar2.Part64

end Part64HayesTraceCh2

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisBrunTags. See entry for licenses and changes.
section Part63CompactAxisBrunTags
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34
open scoped Classical
noncomputable section
noncomputable local instance localFinite56x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K]
  {n d t l z R e : ℕ} {D A M F h : K[X]} {I : Finset K[X]}

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compact_axis_bracket_gate
    (hd : D.Monic) (ha : A.Monic) (hm : M ∣ D*A+h) :
    IsCoprime h (D*A) ↔ (IsCoprime D M ∧ IsCoprime (D*M) h) ∧ IsCoprime h A := by
  simpa only [mul_divByMonic_cancel_left _ hd] using
    (compactBrun_crt_gate (hd.mul ha) hd (dvd_mul_right D A) hm)

set_option maxHeartbeats 4000000 in
private theorem compact_axis_inner_bracket (l : ℕ) (β γ κ : K[X] → ℝ)
    (hd : D.Monic) (ha : A.Monic) (hne : D*A+h ≠ 0) :
    ((if IsCoprime h (D*A) then β D * compactBrunMu A *
        compactBrunRow l γ (fun F => compactBrunMu F * κ F) (D*A+h) else 0 : ℝ) : ℂ) =
    ∑ M ∈ compactAxisInnerSet D A h l,
      compactAxisCoupled h (fun Z => (muK Z:ℂ)) (fun Z => (β Z:ℂ))
        (fun M F => (γ M:ℂ)*(κ F:ℂ)) D A M ((D*A+h) /ₘ M) := by
  by_cases hc : IsCoprime h (D*A)
  · have he : compactAxisInnerSet D A h l = compactBrunDivs l (D*A+h) := by
      ext P
      rw [compactAxisInnerSet,mem_filter,mem_monicDivisorsK hne,mem_compactBrunDivs]
      exact ⟨fun ht => ⟨ht.1.1,ht.2.1,ht.1.2⟩,
        fun ht => ⟨⟨ht.1,ht.2.2⟩,ht.2.1,((compact_axis_bracket_gate hd ha ht.2.2).mp hc).1.2⟩⟩
    have hA := hc.of_mul_right_right
    rw [he,ite_eq_left hc,compactBrunRow,mul_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun P _ => ?_
    simp only [compactAxisCoupled,ite_eq_left hA,compactBrunMu,Complex.ofReal_mul,
      Complex.ofReal_intCast]
    ring
  · rw [ite_eq_right hc,Complex.ofReal_zero]
    symm
    apply sum_eq_zero
    intro P hP
    have ht := (mem_filter.mp hP).2.2
    have hA : ¬IsCoprime h A := fun hu => hc (ht.of_mul_left_left.symm.mul_right hu)
    simp [compactAxisCoupled,hA]

set_option maxHeartbeats 4000000 in
private theorem compact_axis_source_reindex (d t : ℕ) (he : d+t=n)
    (f : K[X] → K[X] → ℂ) (D : MonicDegK K d) :
    (∑ F : MonicDegK K n, if D.val ∣ F.val then f (F.val /ₘ D.val) F.val else 0) =
      ∑ A : MonicDegK K t, f A.val (D.val*A.val) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun A _ => (⟨D.val*A.val,D.property.1.mul A.property.1,
    by rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,he]⟩ : MonicDegK K n))
  · intro A _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro A _ B _ hAB
    exact Subtype.ext (mul_left_cancel₀ D.property.1.ne_zero (congrArg Subtype.val hAB))
  · intro F hF
    obtain ⟨hm,hq,hdeg⟩ := compactBrun_quotient F.property.1 D.property.1 (mem_filter.mp hF).2
    rw [D.property.2,F.property.2] at hdeg
    exact ⟨⟨_,hm,by omega⟩,mem_univ _,Subtype.ext hq⟩
  · intro A _
    dsimp only
    rw [mul_divByMonic_cancel_left _ D.property.1]

set_option maxHeartbeats 4000000 in
theorem compact_axis_bracket_source [CharP K 2] (d l a : ℕ) (he : d+(l+a)=n)
    (hd : h.degree < n) (β γ κ : K[X] → ℝ) :
    ((movingGatedBracket n h (compactBrunRow d β compactBrunMu)
      (compactBrunRow l γ (fun F => compactBrunMu F*κ F))) : ℂ) =
    compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a
      (compactAxisCoupled h (fun A => (muK A:ℂ)) (fun D => (β D:ℂ))
        (fun M F => (γ M:ℂ)*(κ F:ℂ))) := by
  let w := compactBrunRow l γ (fun F => compactBrunMu F*κ F)
  let g (D A F : K[X]) : ℂ :=
    ((if IsCoprime h F then β D*compactBrunMu A*w (F+h) else 0 : ℝ) : ℂ)
  have key (F : MonicDegK K n) :
      ((if IsCoprime h F.val then
        compactBrunRow d β compactBrunMu F.val * w (F.val+h) else 0 : ℝ) : ℂ) =
      ∑ D : MonicDegK K d, if D.val∣F.val then g D.val (F.val /ₘ D.val) F.val else 0 := by
    rw [compactBrunRow_univ d]
    by_cases hc : IsCoprime h F.val
    · rw [ite_eq_left hc,sum_mul,Complex.ofReal_sum]
      refine sum_congr rfl fun D _ => ?_
      by_cases hh : D.val∣F.val <;> simp [hc,hh,g]
    · simp [hc,g]
  rw [movingGatedBracket,Complex.ofReal_sum,compactAxisSourceSum]
  change (∑ F : MonicDegK K n, ((if IsCoprime h F.val then
    compactBrunRow d β compactBrunMu F.val * w (F.val+h) else 0 : ℝ) : ℂ)) = _
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [compact_axis_source_reindex d (l+a) he (g D.val) D]
  refine sum_congr rfl fun A _ => ?_
  have hm := D.property.1.mul A.property.1
  have hdeg : (D.val*A.val).natDegree = n := by
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,he]
  have hne : D.val*A.val+h ≠ 0 := (monicMovingShift hd ⟨_,hm,hdeg⟩).property.1.ne_zero
  exact compact_axis_inner_bracket l β γ κ D.property.1 A.property.1 hne

set_option maxHeartbeats 4000000 in
def compactBrunAxisAll (I : Finset K[X]) (R : ℕ) : Finset K[X] :=
  (I.powerset.filter (fun S => S.card ≤ R)).image (fun S => ∏ P ∈ S,P)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrunAxisAll_spec
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) {E : K[X]} (he : E ∈ compactBrunAxisAll I R) :
    E.Monic ∧ Squarefree E := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp he
  have hgood := compactBrun_tag_squarefree I hI (mem_powerset.mp (mem_filter.mp hS).1)
  exact ⟨hgood.1,hgood.2.1⟩

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrunAxisAll_degree
    (hz : ∀ P ∈ I, P.Monic ∧ P.natDegree ≤ z)
    {E : K[X]} (he : E ∈ compactBrunAxisAll I R) :
    E.natDegree ≤ R*z := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp he
  have hs := mem_powerset.mp (mem_filter.mp hS).1
  have hm (P : K[X]) (hp : P ∈ S) := (hz P (hs hp)).1
  rw [natDegree_prod_of_monic _ _ hm]
  calc
    _ ≤ ∑ _ ∈ S,z := sum_le_sum (fun P hP => (hz P (hs hP)).2)
    _ = S.card*z := by simp
    _ ≤ R*z := Nat.mul_le_mul_right _ (mem_filter.mp hS).2

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem compactBrunU_axis_labels (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (F : K[X]) :
    compactBrunU I R F =
      ∑ E ∈ (compactBrunAxisAll I R).filter (fun E => E ∣ F), (muK E:ℝ) := by
  rw [compactBrunU,compactBrunWeight,compactBrunAxisAll,sum_filter,
    sum_image (fun S hS T hT h => compactBrun_tag_injective I hI
      (mem_powerset.mp (mem_filter.mp hS).1) (mem_powerset.mp (mem_filter.mp hT).1) h),
    sum_filter]
  refine sum_congr rfl fun S hS => ?_
  have hμ := (compactBrun_tag_squarefree I hI (mem_powerset.mp hS)).2.2
  by_cases hc : S.card ≤ R <;> simp [one_mul,hc,hμ]

set_option maxHeartbeats 4000000 in
theorem compactBrunU_axis_bound (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunU I R F| ≤ compactDivisorMass F := by
  rw [compactBrunU_axis_labels R hI]
  let S := (compactBrunAxisAll I R).filter (fun E => E ∣ F)
  have hsub : S ⊆ monicDivisorsK F := by
    intro E hE
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hE
    exact (mem_monicDivisorsK hF.ne_zero).mpr ⟨(compactBrunAxisAll_spec hI h₀).1,h₁⟩
  calc
    _ ≤ ∑ E ∈ S, |(muK E:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S,(1:ℝ) := by
      refine sum_le_sum fun E _ => ?_
      exact_mod_cast abs_muK_le_one E
    _ = S.card := by simp
    _ ≤ compactDivisorMass F := by
      unfold compactDivisorMass
      exact_mod_cast card_le_card hsub

set_option maxHeartbeats 4000000 in
theorem compactBrunUp_axis_bound (R e : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunTagsOn I R e (compactBrunU I R) F| ≤ compactDivisorMass F ^ 2 := by
  rw [sq]
  exact compactBrunTagsOn_abs_le hF R e hI (compactBrunU I R)
    (compactDivisorMass_nonneg F) (fun A hA hd =>
      (compactBrunU_axis_bound R hI hA).trans (compactDivisorMass_mono hd hF.ne_zero))

set_option maxHeartbeats 4000000 in
def CompactBrunAxisShape (n : ℕ) (h : K[X]) (d l z : ℕ) (b : ℝ) : Prop :=
  ∃ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ 2) ∧
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ 2) ∧
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) ∧
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ 2 * compactDivisorMass E ^ 2) ∧
    (b:ℂ) = compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
      (compactAxisCoupled h α β (compactAxisTag
        (fun M F => (L M).filter (fun E => E ∣ F)) γ))

set_option maxHeartbeats 4000000 in
private theorem compact_axis_tau_one (hF : F.Monic) : 1 ≤ compactDivisorMass F ^ 2 :=
  one_le_pow₀ (compactDivisorMass_one_le hF.ne_zero)

set_option maxHeartbeats 4000000 in
private theorem compact_axis_tau_short (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunU I R F| ≤ compactDivisorMass F ^ 2 := by
  rw [sq]
  exact (compactBrunU_axis_bound R hI hF).trans (le_mul_of_one_le_right
    (compactDivisorMass_nonneg F) (compactDivisorMass_one_le hF.ne_zero))

set_option maxHeartbeats 4000000 in
theorem compact_axis_bracket_shape [CharP K 2] (hd : h.degree < n)
    (hle : d+l ≤ n) (β γ κ : K[X] → ℝ) (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2)
    (hγ : ∀ M : K[X], M.Monic → |γ M| ≤ compactDivisorMass M ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z)
    (hc : ∀ E ∈ S, |c E| ≤ 1)
    (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    CompactBrunAxisShape n h d l z (movingGatedBracket n h
      (compactBrunRow d β compactBrunMu)
      (compactBrunRow l γ (fun F => compactBrunMu F*κ F))) := by
  let L (M : K[X]) := if M.Monic then S else ∅
  have hmem (M : K[X]) (E : K[X]) (he : E ∈ L M) : M.Monic ∧ E ∈ S := by
    by_cases hm : M.Monic
    · exact ⟨hm,by simpa only [L,ite_eq_left hm] using he⟩
    · simp [L,hm] at he
  refine ⟨fun A => (muK A:ℂ),fun D => (β D:ℂ),L,
    fun M E => (γ M:ℂ)*(c E:ℂ),?_,?_,?_,?_,?_⟩
  · intro A
    refine le_trans ?_ (compact_axis_tau_one A.property.1)
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one A.val
  · intro D
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hβ D.val D.property.1
  · exact fun M E he => hS E (hmem M E he).2
  · intro M E he
    obtain ⟨hm,hs⟩ := hmem M E he
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hγ M hm) ((hc E hs).trans (compact_axis_tau_one (hS E hs).1))
      (abs_nonneg _) (sq_nonneg _)
  · have hn : d+(l+(n-d-l)) = n := by omega
    rw [compact_axis_bracket_source d l (n-d-l) hn hd,compactAxisSourceSum,compactAxisSourceSum]
    refine sum_congr rfl fun D _ => sum_congr rfl fun A _ => sum_congr rfl fun M hM => ?_
    have hm := D.property.1.mul A.property.1
    have hdeg : (D.val*A.val).natDegree = n := by
      rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,hn]
    have hne : D.val*A.val+h ≠ 0 := (monicMovingShift hd ⟨_,hm,hdeg⟩).property.1.ne_zero
    have hmon := ((mem_monicDivisorsK hne).mp (mem_filter.mp hM).1).1
    simp only [compactAxisCoupled,compactAxisTag,hκ,Complex.ofReal_sum,mul_sum,L,ite_eq_left hmon]

set_option maxHeartbeats 4000000 in
theorem compact_axis_plain_shape [CharP K 2] (hd : h.degree < n) (hle : d+l ≤ n) :
    CompactBrunAxisShape n h d l 0
      (movingGatedBracket n h (compactBrunPlain d) (compactBrunPlain l)) := by
  simpa only [compactBrunPlain,mul_one] using
    compact_axis_bracket_shape (z:=0) hd hle (fun _ => 1) (fun _ => 1) (fun _ => 1)
      {1} (fun _ => 1)
      (fun _ hm => by simpa using compact_axis_tau_one hm)
      (fun _ hm => by simpa using compact_axis_tau_one hm)
      (by simp) (by simp) (by intro F; rw [sum_filter,sum_singleton,ite_eq_left (one_dvd _)])

set_option maxHeartbeats 4000000 in
private theorem compact_axis_down_shape [CharP K 2] (hd : h.degree < n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (he : e ≤ R*z)
    (hle : d+l ≤ n) (β : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2) :
    CompactBrunAxisShape n h d l (R*z)
      (movingGatedBracket n h (compactBrunRow d β compactBrunMu)
        (compactBrunRow l (fun _ => 1)
          (fun A => compactBrunMu A * compactBrunTagsOn I R e (fun _ => 1) A))) := by
  refine compact_axis_bracket_shape hd hle β (fun _ => 1)
    (compactBrunTagsOn I R e (fun _ => 1)) (compactBrunTagPolys I R e) (fun _ => 1)
    hβ (fun _ hm => by simpa using compact_axis_tau_one hm) ?_ (by simp) ?_
  · intro E hE
    obtain ⟨hm,_,hdeg⟩ := compactBrunTagPolys_spec hI hE
    exact ⟨hm,hdeg.trans_le he⟩
  · intro F
    rw [compactBrunTagsOn_poly_sum R e hI,sum_filter]

set_option maxHeartbeats 4000000 in
theorem compact_axis_four_shapes [CharP K 2] {i j : ℕ} (hd : h.degree < n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (he : e ≤ R*z) (hle : i+j+e ≤ n) :
    CompactBrunAxisShape n h j (i-e) (R*z)
      (movingGatedBracket n h (compactBrunPlain j) (compactBrunDown I R i e)) ∧
    CompactBrunAxisShape n h i (j-e) (R*z)
      (movingGatedBracket n h (compactBrunShort I R i) (compactBrunDown I R j e)) ∧
    CompactBrunAxisShape n h (i+e) j (R*z)
      (movingGatedBracket n h (compactBrunUp I R i e) (compactBrunShort I R j)) ∧
    CompactBrunAxisShape n h (j+e) i (R*z)
      (movingGatedBracket n h (compactBrunUp I R j e) (compactBrunDouble I R i)) := by
  have hIp (P : K[X]) (hp : P ∈ I) := And.intro (hI P hp).1 (hI P hp).2.1
  have hIz (P : K[X]) (hp : P ∈ I) := And.intro (hI P hp).1 (hI P hp).2.2
  have hU (F : K[X]) (hm : F.Monic) := compact_axis_tau_short R hIp hm
  have hT (F : K[X]) (hm : F.Monic) := compactBrunUp_axis_bound R e hIp hm
  refine ⟨compact_axis_down_shape hd hIp he (by omega) (fun _ => 1)
      (fun _ hm => by simpa using compact_axis_tau_one hm),
    compact_axis_down_shape hd hIp he (by omega) (compactBrunU I R) hU,?_,?_⟩
  · simpa only [compactBrunShort,compactBrunUp,mul_one] using
      compact_axis_bracket_shape (d:=i+e) (l:=j) (z:=R*z) hd (by omega)
        (compactBrunTagsOn I R e (compactBrunU I R)) (compactBrunU I R) (fun _ => 1)
        {1} (fun _ => 1) hT hU (by simp) (by simp) (by intro F; rw [sum_filter,sum_singleton,ite_eq_left (one_dvd _)])
  · refine compact_axis_bracket_shape hd (by omega)
      (compactBrunTagsOn I R e (compactBrunU I R)) (compactBrunU I R) (compactBrunU I R)
      (compactBrunAxisAll I R) (fun E => (muK E:ℝ)) hT hU ?_ ?_
      (compactBrunU_axis_labels R hIp)
    · exact fun E hE => ⟨(compactBrunAxisAll_spec hIp hE).1,
        compactBrunAxisAll_degree hIz hE⟩
    · intro E _
      exact_mod_cast abs_muK_le_one E

end
end SuperPolyChar2.Part63

end Part63CompactAxisBrunTags

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneSource. See entry for licenses and changes.
section Part64AxisOneSource
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part63 Part36b1b Part34
open scoped Classical
noncomputable section
noncomputable local instance localFinite56x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] {D M h : K[X]} {d l a : ℕ}
variable {W : Type*} [AddCommMonoid W]

set_option maxHeartbeats 4000000 in
def axisOneSourceSum (n : ℕ) (h : K[X]) (d e : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) : ℂ :=
  ∑ D : MonicDegK K d, ∑ A : MonicDegK K (n-1-d),
    ∑ M ∈ (compactBrunDivs e (D.val*A.val+h)).filter
      (fun M => IsCoprime D.val M ∧ IsCoprime (D.val*M) h),
      if IsCoprime h A.val then
        β D.val * α A.val * (muK ((D.val*A.val+h)/ₘ M):ℂ) *
          tag M ((D.val*A.val+h)/ₘ M) else 0

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisOne_shift_degree {n : ℕ} {F : K[X]} (hF : IsMonicOfDegree F n)
    (hh : IsMonicOfDegree h (n+1)) : IsMonicOfDegree (F+h) (n+1) := by
  have hz : F.degree < h.degree := by
    rw [degree_eq_natDegree hF.ne_zero,degree_eq_natDegree hh.ne_zero,
      hF.natDegree_eq,hh.natDegree_eq,Nat.cast_lt]
    omega
  simpa only [add_comm F h] using
    (show IsMonicOfDegree (h+F) (n+1) from
      ⟨(natDegree_add_eq_left_of_degree_lt hz).trans hh.natDegree_eq,
        hh.monic.add_of_left hz⟩)

set_option maxHeartbeats 4000000 in
theorem axisOne_source_eq {n : ℕ} (hn : d+l≤ n-1) (hpos : 1≤ n)
    (hh : IsMonicOfDegree h n) (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) :
    axisOneSourceSum n h d l α β tag =
      compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-1-d-l)
        (compactAxisCoupled h α β tag) := by
  unfold axisOneSourceSum compactAxisSourceSum
  rw [show l+(n-1-d-l)=n-1-d by omega]
  refine sum_congr rfl fun D _ => sum_congr rfl fun A _ => ?_
  have hn' : d+(n-1-d)+1=n := by omega
  have hprod : IsMonicOfDegree (D.val*A.val) (d+(n-1-d)) :=
    (show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
      (show IsMonicOfDegree A.val (n-1-d) from ⟨A.property.2,A.property.1⟩)
  have hs := axisOne_shift_degree hprod (hn'.symm ▸ hh)
  have hsame : (compactBrunDivs l (D.val*A.val+h)).filter
      (fun M => IsCoprime D.val M ∧ IsCoprime (D.val*M) h) =
      compactAxisInnerSet D.val A.val h l := by
    ext M
    simp only [compactAxisInnerSet,mem_filter,mem_monicDivisorsK hs.ne_zero,
      mem_compactBrunDivs]
    constructor
    · rintro ⟨⟨hm,hd,hdiv⟩,_,hg⟩
      exact ⟨⟨hm,hdiv⟩,hd,hg⟩
    · rintro ⟨⟨hm,hd⟩,he,hg⟩
      have hC : IsCoprime D.val (D.val*A.val+h) := by
        rw [add_comm]
        exact hg.of_mul_left_left.add_mul_left_right A.val
      exact ⟨⟨hm,he,hd⟩,hC.of_isCoprime_of_dvd_right hd,hg⟩
  rw [hsame]
  refine sum_congr rfl fun M _ => ?_
  unfold compactAxisCoupled
  split_ifs <;> ring

set_option maxHeartbeats 4000000 in
theorem axisOne_full_sum (l a : ℕ) (hD : D.Monic)
    (hh : IsMonicOfDegree h (D.natDegree+(l+a)+1))
    (w : K[X] → K[X] → K[X] → W) :
    (∑ A : MonicDegK K (l+a), ∑ M ∈ compactAxisInnerSet D A.val h l,
      w A.val M ((D*A.val+h) /ₘ M)) =
    ∑ M ∈ compactShortSide D h l, ∑ X₀ : MonicDegK K a,
      w ((compactAxisLift D h M).1+M*X₀.val) M (D*X₀.val+(compactAxisLift D h M).2) := by
  have hne (A : MonicDegK K (l+a)) : D*A.val+h ≠ 0 :=
    (axisOne_shift_degree ((show IsMonicOfDegree D D.natDegree from ⟨rfl,hD⟩).mul
      (show IsMonicOfDegree A.val (l+a) from ⟨A.property.2,A.property.1⟩)) hh).ne_zero
  simp_rw [fun A => compact_axis_inner_eq (hne A) l, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  rw [← sum_filter]
  obtain ⟨hm,hc,_⟩ := compactShortSide_mem.mp hM
  exact compact_axis_lift_sum a hm hc h (fun A F => w A M F)

set_option maxHeartbeats 4000000 in
theorem axisOne_shifted_product_moment (d a c : ℕ)
    (hh : IsMonicOfDegree h (d+a+1)) :
    (∑ D : MonicDegK K d, ∑ A : MonicDegK K a,
        (((monicDivisorsK (D.val*A.val)).card:ℝ) *
          ((monicDivisorsK (D.val*A.val+h)).card:ℝ))^c) ≤
        ((↑(d+a:ℕ):ℝ)+2)^(2^((c+1)*2)-1) * (qK K:ℝ)^(d+a+1) := by
  let T := fun X : K[X] => ((monicDivisorsK X).card:ℝ)
  let w := fun X : K[X] => (T X*T (X+h))^c
  refine (divisor_product_sum_le K d a w (by intro F; unfold w T; positivity)).trans ?_
  have hpoint (F : MonicDegK K (d+a)) :
      2 * (T F.val * w F.val) ≤ T F.val^((c+1)*2) + T (F.val+h)^((c+1)*2) := by
    have hf := (axisOne_shift_degree
      (show IsMonicOfDegree F.val (d+a) from ⟨F.property.2,F.property.1⟩) hh).ne_zero
    have hpos : 1 ≤ T (F.val+h) := by
      have hn : 0 < (monicDivisorsK (F.val+h)).card :=
        card_pos.mpr ⟨1,(mem_monicDivisorsK hf).mpr ⟨monic_one,one_dvd _⟩⟩
      unfold T
      exact_mod_cast (show 1 ≤ (monicDivisorsK (F.val+h)).card from hn)
    have ht : T F.val * w F.val ≤ T F.val^(c+1)*T (F.val+h)^(c+1) := by
      rw [← mul_pow,pow_succ]
      calc
        _ = (T F.val*T (F.val+h))^c * T F.val := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by unfold T; positivity) hpos) (by unfold T; positivity)
    rw [pow_mul,pow_mul]
    nlinarith only [ht,sq_nonneg (T F.val^(c+1)-T (F.val+h)^(c+1))]
  have hsum := sum_le_sum (s := univ) (fun F _ => hpoint F)
  rw [← mul_sum,sum_add_distrib] at hsum
  let i : MonicDegK K (d+a) ↪ MonicDegK K (d+a+1) :=
    ⟨fun F =>
      let hF := axisOne_shift_degree
        (show IsMonicOfDegree F.val (d+a) from ⟨F.property.2,F.property.1⟩) hh
      ⟨F.val+h,hF.monic,hF.natDegree_eq⟩,
      fun _ _ he => Subtype.ext (add_right_cancel (congrArg Subtype.val he))⟩
  have hshift : (∑ F : MonicDegK K (d+a), T (F.val+h)^((c+1)*2)) ≤
      ∑ F : MonicDegK K (d+a+1), T F.val^((c+1)*2) := by
    change (∑ F : MonicDegK K (d+a), T (i F).val ^ ((c+1)*2)) ≤ _
    rw [← Finset.sum_map (s:=univ) i (fun F => T F.val ^ ((c+1)*2))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  let N := (↑(d+a:ℕ):ℝ)+2
  let E := 2^((c+1)*2)-1
  let q : ℝ := qK K
  have hq : 1≤ q := by unfold q; exact_mod_cast (show 1≤ qK K from Fintype.card_pos)
  have h₀ : (∑ F : MonicDegK K (d+a), T F.val^((c+1)*2)) ≤ N^E*q^(d+a+1) :=
    (divisor_moment_real_le K ((c+1)*2) (d+a)).trans (by
      have hn : (↑(d+a:ℕ):ℝ)+1≤ N := by unfold N; norm_num
      have he : d+a≤ d+a+1 := Nat.le_succ _
      unfold E q
      gcongr)
  have h₁ : (∑ F : MonicDegK K (d+a+1), T (F.val)^((c+1)*2)) ≤ N^E*q^(d+a+1) := by
    unfold N E q
    push_cast
    convert divisor_moment_real_le K ((c+1)*2) (d+a+1) using 1
    push_cast
    ring
  have hs := hsum.trans (add_le_add h₀ (hshift.trans h₁))
  rw [← two_mul] at hs
  exact le_of_mul_le_mul_left hs (by norm_num : (0:ℝ)<2)

variable [CharP K 2]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisOne_lift_second (R : Finset (MonicDegK K d)) (l a c : ℕ)
    (hh : IsMonicOfDegree h (d+(l+a)+1))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D ∈ R, ∑ M ∈ compactShortSide D.val h l, ∑ X₀ : MonicDegK K a,
      ‖compactAxisLiftedWeight h w D.val M X₀.val‖^2) ≤
      ((↑(d+(l+a):ℕ):ℝ)+2)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+1) := by
  let T := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hT (D A) : 0 ≤ T D A := mul_nonneg
    (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
  have hsum : (∑ D, ∑ A, T D A^(2*c+1)) ≤
      ((↑(d+(l+a):ℕ):ℝ)+2)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+1) :=
    axisOne_shifted_product_moment d (l+a) (2*c+1) hh
  refine le_trans ?_ hsum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
    (fun D _ _ => sum_nonneg fun A _ => pow_nonneg (hT D A) _))
  refine sum_le_sum fun D hD => ?_
  have hh' : IsMonicOfDegree h (D.val.natDegree+(l+a)+1) := by
    rwa [D.property.2]
  have he := axisOne_full_sum l a D.property.1 hh'
    (fun A M F => ‖w D.val A M F‖^2)
  refine le_trans (le_of_eq he.symm) ?_
  refine sum_le_sum fun A _ => ?_
  have hX := (D.property.1.mul A.property.1).ne_zero
  have hc : ((compactAxisInnerSet D.val A.val h l).card:ℝ) ≤ T D A :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (le_mul_of_one_le_left (compactDivisorMass_nonneg _) (compactDivisorMass_one_le hX))
  refine (sum_le_sum (fun M hM => pow_le_pow_left₀ (norm_nonneg _) (hw D hD A M hM) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ' (T D A), Nat.mul_comm 2 c,pow_mul (T D A)]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

set_option maxHeartbeats 4000000 in
private theorem compact_weight_sum_cs {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (b c : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, ‖w i‖^2 ≤ b i*c i) :
    ‖∑ i ∈ S, w i‖^2 ≤ (∑ i ∈ S, b i)*(∑ i ∈ S, c i) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul S hb hc hw)

open Part34

set_option maxHeartbeats 4000000 in
theorem axisOne_insert_weight {J : ℕ} (R : Finset (MonicDegK K d)) (l a r c : ℕ)
    (ρ : Fin J → ℕ) (hh : IsMonicOfDegree h (d+(l+a)+1))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w‖^2 ≤
      (((↑(d+(l+a):ℕ):ℝ)+2)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+1)) *
        ∑ D ∈ R, compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r := by
  let f := fun D M (X₀ : MonicDegK K a) => compactAxisLiftedWeight h w D M X₀.val
  let g := fun D M (X₀ : MonicDegK K a) =>
    compactAxisWeight ρ r (sqPartK D) (sqfCoreK D) h (compactAxisLift D h M).2 X₀.val - 1
  let B := fun (D : MonicDegK K d) =>
    ∑ M ∈ compactShortSide D.val h l, ∑ X₀, ‖f D.val M X₀‖^2
  let C := fun (D : MonicDegK K d) =>
    ∑ M ∈ compactShortSide D.val h l, ∑ X₀, ‖g D.val M X₀‖^2
  have hC (D : MonicDegK K d) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r = C D := by
    unfold compactWError
    rw [← (sqPartK_props D.property.1).2.2.2]
  let L := fun D => ∑ M ∈ compactShortSide D h l, ∑ X₀, f D M X₀ * g D M X₀
  have he :
      compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w =
        ∑ D ∈ R, L D.val := by
    unfold compactAxisSourceSum compactAxisInsertedSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun D _ => ?_
    have hh' : IsMonicOfDegree h (D.val.natDegree+(l+a)+1) := by
      rwa [D.property.2]
    rw [axisOne_full_sum l a D.property.1 hh' (w D.val)]
    unfold L f g compactAxisLiftedWeight
    simp_rw [mul_sub,mul_one,sum_sub_distrib]
  rw [he]
  simp_rw [hC]
  have hpos (D : MonicDegK K d) : 0 ≤ C D := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (axisOne_lift_second R l a c hh w hw)
    (sum_nonneg fun D _ => hpos D))
  refine compact_weight_sum_cs R (fun D => L D.val) B C
    (fun D _ => by unfold B; positivity) (fun D _ => hpos D) ?_
  intro D _
  refine compact_weight_sum_cs (compactShortSide D.val h l)
    (fun M => ∑ X₀, f D.val M X₀*g D.val M X₀)
    (fun M => ∑ X₀, ‖f D.val M X₀‖^2)
    (fun M => ∑ X₀, ‖g D.val M X₀‖^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) ?_
  intro M _
  exact compact_weight_sum_cs univ (fun X₀ => f D.val M X₀*g D.val M X₀)
    (fun X₀ => ‖f D.val M X₀‖^2) (fun X₀ => ‖g D.val M X₀‖^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun _ _ => by rw [norm_mul,mul_pow])

end
end SuperPolyChar2.Part64

end Part64AxisOneSource

