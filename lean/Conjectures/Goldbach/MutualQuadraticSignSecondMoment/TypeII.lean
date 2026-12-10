import Mathlib
import Conjectures.Goldbach.SummandConductorCubicDiagonal.PartA
import Conjectures.Goldbach.SummandConductorCubicDiagonal.PartB

/-!
# Type II energy for half-sums

For a conductor `q` and a product `a * b = N - q`, the half-sum restricts the
product to `a * b < q`. At fixed outer factor `b`, expanding the square gives
two conductors `r` and `r - d * b`. Their common support in `a` is an interval,
so the maximal character-sum estimate applies even when its endpoints depend
on both conductors.
-/

namespace QuadSignTypeII

open Finset ArithmeticFunction CubicDiagonal

noncomputable def halfRow (P : Finset ℕ) (N : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ q ∈ P.filter (fun q => q < N ∧ N < 2 * q),
    (f (N - q) : ℂ) * χ q ((N - q : ℕ) : ZMod q)

noncomputable def quadEnergy (X : ℕ) (g : ℕ → ℂ) : ℝ :=
  ∑ N ∈ Finset.Ioc X (2 * X), ‖g N‖ ^ 2

noncomputable def quadCutoff (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))

noncomputable def quadBilinearTail (U V : ℕ) : ArithmeticFunction ℝ :=
  (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
      afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
    (vonMangoldt - afCut V vonMangoldt)

open CubicDiagonalReduction
open scoped BigOperators ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

private def halfAtom (α : ℤ → ℂ) (χ : ℤ → ℤ → ℂ) (p a b : ℤ) : ℂ :=
  if a*b < p then α a * χ p (a*b) else 0

private def halfCorrelation (P : Finset ℕ) (X A : ℕ) (α : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (b r d : ℤ) : ℂ :=
  let S := P.map natToSigned
  ∑ a∈dyadic A, if a-d∈dyadic A ∧ r-d*b∈S ∧
      r+(a-d)*b∈dyadic X then
    halfAtom α (toSignedChar χ) (r-d*b) a b *
      conj (halfAtom α (toSignedChar χ) r (a-d) b) else 0

/-- For fixed b, r and shift d, both half-sum conditions and the target
window cut out a single interval in the unshifted factor. -/
private theorem half_interval (X A : ℕ) (b r d : ℤ) (hb : 0 < b) :
    let S := (Ioc A (2*A)).filter (fun n : ℕ =>
      (n:ℤ)-d ∈ dyadic A ∧ r+((n:ℤ)-d)*b ∈ dyadic X ∧
      (n:ℤ)*b < r-d*b ∧ ((n:ℤ)-d)*b < r)
    ∃ l u : ℕ, l ≤ u ∧ u ≤ 2*A+1 ∧ S = Ico l u := by
  classical
  intro S
  by_cases hs : S.Nonempty
  · let l := S.min' hs
    let t := S.max' hs
    have hl : l∈S := min'_mem _ _
    have ht : t∈S := max'_mem _ _
    have hlt : l≤t := S.min'_le _ ht
    have htop := (mem_Ioc.mp (mem_filter.mp ht).1).2
    refine ⟨l,t+1,by omega,by omega,?_⟩
    ext n
    constructor
    · intro hn
      exact mem_Ico.mpr ⟨S.min'_le _ hn,Nat.lt_succ_of_le (S.le_max' _ hn)⟩
    · intro hn
      obtain ⟨hln,hnt⟩ := mem_Ico.mp hn
      have hnt' : n≤t := by omega
      have hln' : (l:ℤ)≤(n:ℤ) := by exact_mod_cast hln
      have hnt'' : (n:ℤ)≤(t:ℤ) := by exact_mod_cast hnt'
      have hm1 := mul_le_mul_of_nonneg_right (sub_le_sub_right hln' d) hb.le
      have hm2 := mul_le_mul_of_nonneg_right (sub_le_sub_right hnt'' d) hb.le
      have hm3 := mul_le_mul_of_nonneg_right hnt'' hb.le
      simp only [S,mem_filter,mem_Ioc,dyadic,mem_Icc] at hl ht ⊢
      omega
  · exact ⟨0,0,le_rfl,by omega,by simp [Finset.not_nonempty_iff_eq_empty.mp hs]⟩

private theorem half_row_from_interval (P : Finset ℕ) (X A R : ℕ) (α : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (b r d : ℤ) (M : ℝ)
    (hb : 0<b) (hp : r-d*b∈P.map natToSigned) (hR : 2*A<2^R)
    (hM : ∀ l u:ℕ,l≤u → u≤2^R →
      ‖∑ n∈Finset.Ico l u,
        typeIISequence A α χ r d n * χ (r-d*b).toNat (n:ZMod (r-d*b).toNat)‖ ≤ M) :
    ‖halfCorrelation P X A α χ b r d‖ ≤ M := by
  classical
  let C := toSignedChar χ (r-d*b) b * conj (toSignedChar χ r b)
  let f (n:ℕ) := typeIISequence A α χ r d n * χ (r-d*b).toNat (n:ZMod (r-d*b).toNat)
  let S := (Ioc A (2*A)).filter (fun n : ℕ =>
    (n:ℤ)-d ∈ dyadic A ∧ r+((n:ℤ)-d)*b ∈ dyadic X ∧
    (n:ℤ)*b < r-d*b ∧ ((n:ℤ)-d)*b < r)
  obtain ⟨l,u,hlu,hu,hS⟩ := half_interval X A b r d hb
  have he : halfCorrelation P X A α χ b r d = C * ∑ n∈S, f n := by
    unfold halfCorrelation
    rw [←map_nat_dyadic A,Finset.sum_map,Finset.mul_sum]
    dsimp only [S]
    rw [Finset.sum_filter]
    refine sum_congr rfl fun n hn => ?_
    rw [map_nat_dyadic]
    have ha := (dyadic_nat_mem A n).mpr hn
    change (if (n:ℤ)-d∈dyadic A ∧ r-d*b∈P.map natToSigned ∧
        r+((n:ℤ)-d)*b∈dyadic X then
        halfAtom α (toSignedChar χ) (r-d*b) n b *
        conj (halfAtom α (toSignedChar χ) r ((n:ℤ)-d) b) else 0) = _
    by_cases hc : (n:ℤ)-d∈dyadic A
    · by_cases hN : r+((n:ℤ)-d)*b ∈ dyadic X
      · by_cases h1 : (n:ℤ)*b < r-d*b
        · by_cases h2 : ((n:ℤ)-d)*b < r
          · simp only [hc,hN,hp,h1,h2,ha,halfAtom,f,C,typeIISequence,and_self,ite_true]
            simp [toSignedChar]
            ring
          · simp [hc,hN,hp,h2,halfAtom]
        · simp [hc,hN,hp,h1,halfAtom]
      · simp [hN]
    · simp [hc]
  have hphase : ‖C‖≤1 := by
    dsimp only [C]
    rw [Complex.norm_mul,Complex.norm_conj]
    simpa only [one_mul] using mul_le_mul (toSignedChar_norm χ _ _)
      (toSignedChar_norm χ _ _) (norm_nonneg _) zero_le_one
  change S = Ico l u at hS
  rw [he,hS,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hphase).trans (hM l u hlu (by omega))

private theorem fixed_budget (P : Finset ℕ) (X A B R : ℕ) (α : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (r d : ℤ) (W δ M : ℝ)
    (hd : d≠0)
    (hR : 2*A<2^R)
    (hW : 0≤W) (hδ : 0≤δ) (hα : ∀ a∈dyadic A,‖α a‖≤W)
    (hcount : ((CubicExceptional.exceptional P R χ (typeIISequence A α χ r d)
      ((A:ℝ)*W^2*δ)).card:ℝ)≤M) :
    (∑ b∈dyadic B, ‖halfCorrelation P X A α χ b r d‖) ≤
      ((A:ℝ)*W^2)*((B:ℝ)*δ+M) := by
  classical
  let Pz := P.map natToSigned
  let S := (dyadic B).filter (fun b => r-d*b∈Pz)
  let E := CubicExceptional.exceptional P R χ (typeIISequence A α χ r d) ((A:ℝ)*W^2*δ)
  let bad (p : ℤ) : Prop := p.toNat∈E
  have hPbad : ((Pz.filter bad).card:ℝ)≤M := by
    have hh : (Pz.filter bad).card≤E.card := by
      refine Finset.card_le_card_of_injOn Int.toNat ?_ ?_
      · intro p hp
        exact (Finset.mem_filter.mp (show p∈Pz.filter bad from hp)).2
      · intro p hp q hq h
        have hp' := natSigned_nonneg (Finset.mem_filter.mp (show p∈Pz.filter bad from hp)).1
        have hq' := natSigned_nonneg (Finset.mem_filter.mp (show q∈Pz.filter bad from hq)).1
        omega
    exact (Nat.cast_le.mpr hh).trans hcount
  have hS : (S.card:ℝ)≤(B:ℝ) := by
    apply Nat.cast_le.mpr
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (typeII_dyadic_card B)
  have hsum : (∑ b∈S, ‖halfCorrelation P X A α χ b r d‖) =
      ∑ b∈dyadic B, ‖halfCorrelation P X A α χ b r d‖ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hb'
    have hpn : r-d*b∉Pz := fun hp => hb' (Finset.mem_filter.mpr ⟨hb,hp⟩)
    have hpn2 : r-d*b∉P.map natToSigned := hpn
    simp [halfCorrelation,hpn2]
  rw [←hsum]
  refine typeII_budget_fixed_row S Pz r d hd bad
    (fun b hb => (Finset.mem_filter.mp hb).2) _ B M ((A:ℝ)*W^2) δ
      (by positivity) hδ hS hPbad ?_ ?_
  · intro b hb _
    obtain ⟨hbB,hp⟩ := Finset.mem_filter.mp hb
    have hb' : 0<b := by have := Finset.mem_Icc.mp hbB; omega
    apply half_row_from_interval P X A R α χ b r d _ hb' hp hR
    intro l u _ _
    exact typeII_sequence_trivial A α χ r d _ (Ico l u) W hW hα
  · intro b hb hgood
    obtain ⟨hbB,hp⟩ := Finset.mem_filter.mp hb
    have hb' : 0<b := by have := Finset.mem_Icc.mp hbB; omega
    apply half_row_from_interval P X A R α χ b r d _ hb' hp hR
    intro l u hlu hu
    apply not_lt.mp
    intro hbad
    exact hgood (Finset.mem_filter.mpr ⟨signed_mem_toNat P hp,⟨l,u,hlu,hu,hbad⟩⟩)

private def blockEnergy (P : Finset ℕ) (X A B : ℕ) (α β : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) : ℝ :=
  let u := halfAtom α (toSignedChar χ)
  ∑ N∈dyadic (X:ℤ),
    ‖∑ b∈dyadic B, β b*typeIIRow (P.map natToSigned) (dyadic A) u N b‖^2

private theorem block_bound (P : Finset ℕ) (X A B R : ℕ) (α β : ℤ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (W δ M C : ℝ)
    (hP : P.card≤2*X) (hA : 0<A) (hB : 0<B)
    (hR : 2*A<2^R)
    (hW : 0≤W) (hδ : 0≤δ) (hM : 0≤M) (hC : 0≤C)
    (hAB : (A:ℝ)*(B:ℝ)≤C*(X:ℝ))
    (hα : ∀ a∈dyadic A,‖α a‖≤W) (hβ : (∑ b∈dyadic B,‖β b‖^2)≤(B:ℝ)*W^2)
    (hcount : ∀ r∈P.map natToSigned,∀ d∈shifts A,d≠0 →
      ((CubicExceptional.exceptional P R χ (typeIISequence A α χ r d)
        ((A:ℝ)*W^2*δ)).card:ℝ)≤M) :
    blockEnergy P X A B α β χ ≤
      (4*W^2)^2*C^2*(X:ℝ)^3*((A:ℝ)⁻¹+δ+M/(B:ℝ)) := by
  let J := dyadic (X:ℤ)
  let Pz := P.map natToSigned
  let u := halfAtom α (toSignedChar χ)
  let v := halfCorrelation P X A α χ
  let βMass := ∑ b∈dyadic B,‖β b‖^2
  let K := 4*W^2
  let D := (X:ℝ)*(A:ℝ)*(B:ℝ)*K
  let G := (X:ℝ)*(A:ℝ)*((B:ℝ)*(A:ℝ)*δ)*K
  let H := (X:ℝ)*(A:ℝ)*((A:ℝ)*M)*K
  have hPcard : (Pz.card:ℝ)≤2*(X:ℝ) := by
    have hn : Pz.card≤2*X := by simpa only [Pz,card_map] using hP
    exact_mod_cast hn
  have hdiag0 : (0:ℤ)∈shifts A := by
    simp only [shifts,Finset.mem_Icc]
    omega
  have hshift : ((shifts (A:ℤ)).erase 0).card≤2*A := by
    refine Finset.card_erase_le.trans ?_
    rw [shifts,Int.card_Icc]
    omega
  have hWcap (b : ℤ) (hb : b∈dyadic B) (r : ℤ) (hr : r∈Pz)
      (a : ℤ) (ha : a∈dyadic A) : ‖u r a b‖^2≤W^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    dsimp only [u,halfAtom]
    split
    · simpa only [norm_mul,mul_one] using
        mul_le_mul (hα a ha) (toSignedChar_norm χ r (a*b)) (norm_nonneg _) hW
    · simpa only [norm_zero] using hW
  have hDiag : (∑ r∈Pz, ∑ b∈dyadic B,‖v b r 0‖) ≤ D := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ b∈dyadic B,∑ r∈Pz,∑ a∈dyadic A,
          ‖if r+a*b∈J then u r a b * conj (u r a b) else 0‖ := by
        refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun r hr => ?_
        change ‖halfCorrelation P X A α χ b r 0‖≤_
        unfold halfCorrelation
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun a ha => ?_
        have hrex := Finset.mem_map.mp (show r∈P.map natToSigned from hr)
        simp [ha,hrex,J,u]
      _ ≤ ((dyadic (B:ℤ)).card:ℝ)*(Pz.card:ℝ)*((dyadic (A:ℤ)).card:ℝ)*W^2 :=
        typeII_diagonal_count (dyadic B) Pz (dyadic A) J u (W^2) (sq_nonneg W) hWcap
      _ ≤ D := by
        rw [typeII_dyadic_card,typeII_dyadic_card]
        dsimp only [D,K]
        calc
          _ ≤ (B:ℝ)*(2*X)*A*W^2 := by gcongr
          _ ≤ _ := by nlinarith [show 0≤(B:ℝ)*X*A*W^2 by positivity]
  have hOff : (∑ r∈Pz,∑ d∈(shifts (A:ℤ)).erase 0,∑ b∈dyadic B,‖v b r d‖) ≤ G+H := by
    let T := ((A:ℝ)*W^2)*((B:ℝ)*δ+M)
    have hT : 0≤T := by dsimp [T]; positivity
    calc
      _ ≤ ∑ r∈Pz,∑ d∈(shifts (A:ℤ)).erase 0,T := by
        refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun d hd => ?_
        exact fixed_budget P X A B R α χ r d W δ M
          (Finset.ne_of_mem_erase hd) hR hW hδ hα
          (hcount r hr d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd))
      _ = (Pz.card:ℝ)*(((shifts (A:ℤ)).erase 0).card:ℝ)*T := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ (2*(X:ℝ))*(2*(A:ℝ))*T := by
        have hS : (((shifts (A:ℤ)).erase 0).card:ℝ)≤2*(A:ℝ) := by exact_mod_cast hshift
        exact mul_le_mul_of_nonneg_right (mul_le_mul hPcard hS (by positivity) (by positivity)) hT
      _ = _ := by dsimp [T,G,H,K]; ring
  have hcorr (b : ℤ) :
      (∑ N∈J,‖typeIIRow Pz (dyadic A) u N b‖^2)≤
        ∑ r∈Pz,∑ d∈shifts A,‖v b r d‖ := by
    let f (N:ℤ) := typeIIRow Pz (dyadic A) u N b
    have hD (a : ℤ) (ha : a∈dyadic A) (c : ℤ) (hc : c∈dyadic A) : a-c∈shifts A :=
      shifts_of_pair ha hc
    have he : ((∑ N∈J,‖f N‖^2:ℝ):ℂ) = ∑ r∈Pz,∑ d∈shifts A,v b r d := by
      simp_rw [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj]
      exact typeII_reindex Pz (dyadic A) J (shifts A) b u hD
    calc
      _ = ‖((∑ N∈J,‖f N‖^2:ℝ):ℂ)‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ ≤ _ := by
        rw [he]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have htotal : (∑ b∈dyadic B,∑ N∈J,‖typeIIRow Pz (dyadic A) u N b‖^2)≤D+G+H := by
    calc
      _ ≤ ∑ b∈dyadic B,∑ r∈Pz,∑ d∈shifts A,‖v b r d‖ := Finset.sum_le_sum fun b _ => hcorr b
      _ = ∑ r∈Pz,∑ d∈shifts A,∑ b∈dyadic B,‖v b r d‖ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
      _ = (∑ r∈Pz,∑ d∈(shifts (A:ℤ)).erase 0,∑ b∈dyadic B,‖v b r d‖) +
          ∑ r∈Pz,∑ b∈dyadic B,‖v b r 0‖ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        exact (Finset.sum_erase_add _ _ hdiag0).symm
      _ ≤ _ := by linarith [add_le_add hOff hDiag]
  have hE : blockEnergy P X A B α β χ ≤ βMass*(D+G+H) :=
    (typeII_cauchy J (dyadic B) β (fun N b => typeIIRow Pz (dyadic A) u N b)).trans
      (mul_le_mul_of_nonneg_left htotal (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hβK : βMass≤(B:ℝ)*K := by
    refine hβ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [K]
    nlinarith [sq_nonneg W]
  exact typeII_aggregate _ βMass D G H X A B δ M K C (by positivity) (by exact_mod_cast hA)
    (by exact_mod_cast hB) hδ hM (by dsimp [K]; positivity) hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hAB hE hβK le_rfl le_rfl le_rfl

private theorem scaled_tail (x A B δ M σ τ η K : ℝ) (hx : 1≤x)
    (hA : x^σ≤2*A) (hB : x^σ≤2*B) (hδ : δ≤x^(-η)) (hM : M≤K*x^τ)
    (hK : 0≤K) (hσ : η≤σ) (hgap : τ+η≤σ) :
    A⁻¹+δ+M/B ≤ (3+2*K)*x^(-η) := by
  have hxp : 0<x := lt_of_lt_of_le zero_lt_one hx
  have hpow := Real.rpow_pos_of_pos hxp σ
  have hA' : 0<A := by linarith [hpow.trans_le hA]
  have hB' : 0<B := by linarith [hpow.trans_le hB]
  have hiA : A⁻¹≤2*x^(-σ) := by
    calc
      _ = 2*(2*A)⁻¹ := by field_simp
      _ ≤ 2*(x^σ)⁻¹ := mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (by positivity : 0<2*A) hpow).mpr hA) (by norm_num)
      _ = _ := by rw [Real.rpow_neg hxp.le]
  have hiB : B⁻¹≤2*x^(-σ) := by
    calc
      _ = 2*(2*B)⁻¹ := by field_simp
      _ ≤ 2*(x^σ)⁻¹ := mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (by positivity : 0<2*B) hpow).mpr hB) (by norm_num)
      _ = _ := by rw [Real.rpow_neg hxp.le]
  have hx1 : x^(-σ)≤x^(-η) := Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hσ)
  have hx2 : x^(τ-σ)≤x^(-η) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hMi : M/B≤(2*K)*x^(-η) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (K*x^τ)*B⁻¹ := mul_le_mul_of_nonneg_right hM (inv_nonneg.mpr hB'.le)
      _ ≤ (K*x^τ)*(2*x^(-σ)) := mul_le_mul_of_nonneg_left hiB (by positivity)
      _ = (2*K)*x^(τ-σ) := by rw [sub_eq_add_neg,Real.rpow_add hxp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx2 (by positivity)
  have hAi := hiA.trans (mul_le_mul_of_nonneg_left hx1 (by norm_num : 0≤(2:ℝ)))
  calc
    _ ≤ 2*x^(-η) + x^(-η) + (2*K)*x^(-η) := add_le_add (add_le_add hAi hδ) hMi
    _ = _ := by ring

private theorem typeII_dyadic_saving_parametric (k : ℕ) (ε σ η : ℝ)
    (hk : 0<k) (hε : 0<ε) (hscale : 5≤σ*(k:ℝ))
    (hσ : η≤σ) (hgap : ε+2*(k:ℝ)*η+η≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℕ) (X Q A B : ℕ) (α β : ℤ→ℂ)
      (χ : (p:ℕ)→DirichletCharacter ℂ p) (W : ℝ),
      P⊆Finset.Ioc Q (2*Q) → Q≤2*X → (∀ p∈P,p.Prime) → (∀ p∈P,χ p≠1) →
      4≤X → 0<A → 0<B → (A:ℝ)*(B:ℝ)≤2*(X:ℝ) →
      (X:ℝ)^σ≤2*(A:ℝ) → (X:ℝ)^σ≤2*(B:ℝ) → 0<W →
      (∀ a∈dyadic A,‖α a‖≤W) → (∑ b∈dyadic B,‖β b‖^2)≤(B:ℝ)*W^2 →
      blockEnergy P X A B α β χ ≤ C*W^4*(X:ℝ)^(3-η) := by
  let τ : ℝ := ε+2*(k:ℝ)*η
  obtain ⟨C₀,hC₀,hmark⟩ := typeII_analytic_exceptions k hk ε hε
  let K : ℝ := C₀*4^k*(8:ℝ)^ε
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨64*(3+2*K),by positivity,?_⟩
  intro P X Q A B α β χ W hP hQ hPr hn hX hA hB hAB hAσ hBσ hW hα hβ
  obtain ⟨R,hR,hRupper⟩ := CubicExceptional.nearby_dyadic (2*A) (by omega)
  let x : ℝ := X
  let L : ℝ := (2:ℝ)^R
  let δ : ℝ := x^(-η)
  let M : ℝ := K*x^τ
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤X by omega)
  have hx0 : 0<x := lt_of_lt_of_le zero_lt_one hx1
  have hAr : 0<(A:ℝ) := by exact_mod_cast hA
  have hBr : (1:ℝ)≤B := by exact_mod_cast hB
  have hAupper : (A:ℝ)≤2*x := (le_mul_of_one_le_right hAr.le hBr).trans hAB
  have hLlo : 2*(A:ℝ)≤L := by dsimp [L]; exact_mod_cast hR.le
  have hLhi : L≤4*(A:ℝ) := by
    have h : (2:ℝ)^R ≤ 2*(2*(A:ℝ)) := by exact_mod_cast hRupper
    dsimp [L]
    linarith
  have hLhi' : L≤8*x := hLhi.trans (by linarith)
  have hδ : 0<δ := Real.rpow_pos_of_pos hx0 _
  have hM : 0≤M := by dsimp [M]; positivity
  have hLpowR : x^5≤L^k := by
    have hlow : x^σ≤L := (show x^σ≤2*(A:ℝ) from hAσ).trans hLlo
    calc
      _ = x^(5:ℝ) := by rw [← Real.rpow_natCast x 5]; norm_num
      _ ≤ x^(σ*(k:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 hscale
      _ = (x^σ)^k := Real.rpow_mul_natCast hx0.le σ k
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow k
  -- The moment uses conductor scale Q. For Q ≤ 2X and X ≥ 4, Q³ ≤ X⁵.
  have hLpow : Q^3≤(2^R)^k := by
    have hh : X^5≤(2^R)^k := by dsimp [x,L] at hLpowR; exact_mod_cast hLpowR
    refine (Nat.pow_le_pow_left hQ 3).trans (le_trans ?_ hh)
    have hx2 : 4^2≤X^2 := Nat.pow_le_pow_left hX 2
    calc
      (2*X)^3 = 8*X^3 := by ring
      _ ≤ X^2*X^3 := Nat.mul_le_mul_right _ (by omega)
      _ = X^5 := by ring
  have hiδ : δ⁻¹=x^η := by dsimp [δ]; rw [Real.rpow_neg hx0.le,inv_inv]
  have hcount (r:ℤ) (hr:r∈P.map natToSigned) (d:ℤ) (_:d∈shifts A) (_:d≠0) :
      ((CubicExceptional.exceptional P R χ (typeIISequence A α χ r d)
        ((A:ℝ)*W^2*δ)).card:ℝ)≤M := by
    have he := hmark P Q A R χ α r d W δ hP hPr hn hA hLpow hW hδ hα
    have hratio : L/(A:ℝ)≤4 := (div_le_iff₀ hAr).mpr hLhi
    refine he.trans ?_
    calc
      _ ≤ C₀*4^k*(8*x)^ε*(δ⁻¹)^(2*k) := by
        have hpow := pow_le_pow_left₀ (by positivity : 0≤L/(A:ℝ)) hratio k
        have hrpow := Real.rpow_le_rpow (by positivity : 0≤L) hLhi' hε.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀.le) hrpow
            (by positivity) (by positivity)) (by positivity)
      _ = M := by
        rw [hiδ, Real.mul_rpow (by norm_num : (0:ℝ)≤8) hx0.le,
          ← Real.rpow_mul_natCast hx0.le]
        dsimp [M,K,τ]
        push_cast
        rw [Real.rpow_add hx0, mul_comm (2*(k:ℝ)) η]
        ring
  have hc : P.card≤2*X := (Finset.card_le_card hP).trans (by rw [Nat.card_Ioc]; omega)
  have hE := block_bound P X A B R α β χ W δ M 2 hc hA hB hR
    hW.le hδ.le hM (by norm_num) hAB hα hβ hcount
  have ht := scaled_tail x A B δ M σ τ η K hx1 hAσ hBσ le_rfl le_rfl hK.le hσ hgap
  refine hE.trans ?_
  calc
    _ ≤ (4*W^2)^2*2^2*x^3*((3+2*K)*x^(-η)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (64*(3+2*K))*W^4*(x^3*x^(-η)) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx0]
      rfl

/-- Unconditional Type-II bound for every nonempty dyadic block. The explicit
coefficient bound and scale factors include the first post-floor block. -/
private theorem dyadic_saving :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℕ) (X Q A B : ℕ) (α β : ℤ→ℂ)
      (χ : (p:ℕ)→DirichletCharacter ℂ p) (W : ℝ),
      P⊆Finset.Ioc Q (2*Q) → Q≤2*X → (∀ p∈P,p.Prime) → (∀ p∈P,χ p≠1) →
      4≤X → 0<A → 0<B → (A:ℝ)*(B:ℝ)≤2*(X:ℝ) →
      (X:ℝ)^((1:ℝ)/100)≤2*(A:ℝ) →
      (X:ℝ)^((1:ℝ)/100)≤2*(B:ℝ) → 0<W →
      (∀ a∈dyadic A,‖α a‖≤W) → (∑ b∈dyadic B,‖β b‖^2)≤(B:ℝ)*W^2 →
      blockEnergy P X A B α β χ ≤ C*W^4*(X:ℝ)^(3-(1:ℝ)/1000000) :=
  typeII_dyadic_saving_parametric 500 (1/1000) (1/100) (1/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def natBlock (P : Finset ℕ) (A B N : ℕ) (α β : ℕ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) : ℂ :=
  ∑ b∈Finset.Ioc B (2*B), β b * ∑ a∈Finset.Ioc A (2*A),
    if N-a*b∈P then
      if a*b < N-a*b then
        α a * χ (N-a*b) ((a*b:ℕ):ZMod (N-a*b))
      else 0
    else 0

private theorem block_eq_nat (P : Finset ℕ) (X A B : ℕ) (α β : ℕ→ℂ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (hP : ∀ p∈P,0<p) :
    blockEnergy P X A B (fun a => α a.toNat) (fun b => β b.toNat) χ =
      ∑ N∈Finset.Ioc X (2*X), ‖natBlock P A B N α β χ‖^2 := by
  unfold blockEnergy
  rw [←map_nat_dyadic X, Finset.sum_map]
  refine Finset.sum_congr rfl fun N hN => ?_
  unfold natBlock
  rw [←map_nat_dyadic B, Finset.sum_map]
  apply congrArg (fun z : ℂ => ‖z‖^2)
  refine Finset.sum_congr rfl fun b hb => ?_
  change (β b * typeIIRow (P.map natToSigned) (dyadic A)
    (halfAtom (fun a => α a.toNat) (toSignedChar χ)) (N:ℤ) (b:ℤ)) = _
  congr 1
  rw [typeIIRow, ←map_nat_dyadic A,Finset.sum_map]
  refine Finset.sum_congr rfl fun a ha => ?_
  change (if (N:ℤ)-(a:ℤ)*(b:ℤ)∈P.map natToSigned then
    halfAtom (fun a => α a.toNat) (toSignedChar χ)
      ((N:ℤ)-(a:ℤ)*(b:ℤ)) (a:ℤ) (b:ℤ) else 0) = _
  have hPN : (N:ℤ)-(a:ℤ)*(b:ℤ)∈P.map natToSigned ↔ N-a*b∈P := by
    simpa only [Int.natCast_mul] using typeII_signed_sub_mem_no_guard P N (a*b) hP
  by_cases hp : N-a*b∈P
  · have hsub : a*b≤N := by have := hP (N-a*b) hp; omega
    have he : (N:ℤ)-(a:ℤ)*(b:ℤ)=((N-a*b:ℕ):ℤ) := by
      rw [Int.ofNat_sub hsub,Int.natCast_mul]
    have hpz : ((N-a*b:ℕ):ℤ)∈P.map natToSigned := Finset.mem_map.mpr ⟨N-a*b,hp,rfl⟩
    rw [he]
    simp only [ite_eq_left hpz,ite_eq_left hp]
    by_cases hq : a*b < N-a*b
    · have hz : (a:ℤ)*(b:ℤ)<((N-a*b:ℕ):ℤ) := by exact_mod_cast hq
      simp only [halfAtom,ite_eq_left hz,ite_eq_left hq,toSignedChar,Int.toNat_natCast,
        Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    · have hz : ¬(a:ℤ)*(b:ℤ)<((N-a*b:ℕ):ℤ) := by exact_mod_cast hq
      simp only [halfAtom,ite_eq_right hz,ite_eq_right hq]
  · simp only [ite_eq_right (fun h => hp (hPN.mp h)),ite_eq_right hp]

private theorem component_le_product (a b : ℕ) (h : 0<a*b) :
    a≤a*b ∧ b≤a*b := by
  have ha : 1≤a := Nat.pos_of_ne_zero (fun h' => by simp [h'] at h)
  have hb : 1≤b := Nat.pos_of_ne_zero (fun h' => by simp [h'] at h)
  exact ⟨by simpa using Nat.mul_le_mul_left a hb, by simpa using Nat.mul_le_mul_right b ha⟩

private theorem divisor_pairs_eq (U V q Y : ℕ) (h : 0<q) (hqY : q≤Y) :
    q.divisorsAntidiagonal.filter (fun ab => U<ab.1 ∧ V<ab.2) =
      ((Ioc U Y) ×ˢ (Ioc V Y)).filter (fun ab => ab.1*ab.2=q) := by
  ext ab
  simp only [mem_filter, Nat.mem_divisorsAntidiagonal, mem_product, mem_Ioc]
  constructor
  · rintro ⟨⟨hm,_⟩,ha,hb⟩
    have hle := component_le_product ab.1 ab.2 (hm ▸ h)
    exact ⟨⟨⟨ha,(hm ▸ hle.1).trans hqY⟩,⟨hb,(hm ▸ hle.2).trans hqY⟩⟩,hm⟩
  · rintro ⟨⟨⟨ha,_⟩,⟨hb,_⟩⟩,hm⟩
    exact ⟨⟨hm,h.ne'⟩,ha,hb⟩

private theorem dyadic_log_four_small (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X →
      (((2*X).log2+1:ℕ):ℝ)^4≤C*(X:ℝ)^ε := by
  let t : ℝ := ε/4
  have ht : 0<t := by dsimp [t]; positivity
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (2:ℝ)^t/(t*Real.log 2)+1
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A^4,pow_pos hA _,?_⟩
  intro X hX
  have hXr : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 : (0:ℝ)≤X := by positivity
  have hlog := Real.log2_le_logb (2*X)
  have hl : ((2*X).log2:ℝ) ≤ ((2:ℝ)^t/(t*Real.log 2)) * (X:ℝ)^t := by
    calc
      _ ≤ Real.logb 2 (↑(2*X:ℕ):ℝ) := hlog
      _ ≤ ((↑(2*X:ℕ):ℝ)^t/t)/(Real.log 2) :=
        div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div (2*X) ht) hlog2.le
      _ = _ := by
        push_cast
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hX0]
        ring
  have hB : (((2*X).log2+1:ℕ):ℝ) ≤ A * (X:ℝ)^t := by
    rw [Nat.cast_add,Nat.cast_one]
    unfold A
    rw [add_mul,one_mul]
    exact add_le_add hl (Real.one_le_rpow hXr ht.le)
  calc
    _ ≤ (A*(X:ℝ)^t)^4 := pow_le_pow_left₀ (by positivity) hB _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hX0]
      dsimp [t]
      congr 2
      ring

private theorem typeII_coefficients_small (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ X U V a b : ℕ, 1≤X → 0<a → a≤4*X → b≤4*X →
      |(((μ : ArithmeticFunction ℝ)-afCut U μ)*(ζ : ArithmeticFunction ℝ)) a|≤K*(X:ℝ)^ε ∧
      |(vonMangoldt-afCut V vonMangoldt) b|≤K*(X:ℝ)^ε := by
  obtain ⟨C,hC,hD⟩ := CubicDivisorSmall.divisor_count_le_rpow hε
  let K : ℝ := (C+ε⁻¹)*(4:ℝ)^ε
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro X U V a b hX ha ha2 hb2
  have h2X : 1≤4*X := by omega
  have hXR : (0:ℝ)≤X := by positivity
  have hc : ((4*X:ℕ):ℝ)^ε = (4:ℝ)^ε*(X:ℝ)^ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) hXR]
  constructor
  · refine (typeII_alpha_abs U a).trans ((hD a ha).trans ?_)
    have hca : (a:ℝ)^ε≤((4*X:ℕ):ℝ)^ε :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha2) hε.le
    rw [hc] at hca
    calc
      _ ≤ C*((4:ℝ)^ε*(X:ℝ)^ε) := mul_le_mul_of_nonneg_left hca hC.le
      _ ≤ _ := by
        unfold K
        rw [add_mul,add_mul,mul_assoc C]
        exact le_add_of_nonneg_right (by positivity)
  · refine (typeII_beta_abs V b (4*X) hb2 h2X).trans ?_
    have hl := Real.log_natCast_le_rpow_div (4*X) hε
    rw [hc] at hl
    refine hl.trans ?_
    unfold K
    rw [div_eq_mul_inv,add_mul,add_mul]
    calc
      _ = (ε⁻¹*(4:ℝ)^ε)*(X:ℝ)^ε := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)


private def actualAlpha (U : ℕ) (a : ℕ) : ℂ := alphaTail U (μ : ArithmeticFunction ℝ) a
private def actualBeta (V : ℕ) (b : ℕ) : ℂ := betaTail V vonMangoldt b

private def factorTerm (P : Finset ℕ) (N U V : ℕ) (χ : (p:ℕ) → DirichletCharacter ℂ p)
    (x : ℕ × ℕ) : ℂ :=
  let n := x.1*x.2
  if N-n∈P ∧ n < N-n then
    actualAlpha U x.1 * actualBeta V x.2 * χ (N-n) (n : ZMod (N-n))
  else 0

private theorem half_factors (P : Finset ℕ) (X N U V : ℕ) (χ : (p:ℕ) → DirichletCharacter ℂ p)
    (hN : N ≤ 2*X) :
    halfRow P N χ (quadBilinearTail U V) =
      ∑ ab ∈ Ioc U (2*X) ×ˢ Ioc V (2*X), factorTerm P N U V χ ab := by
  classical
  let S := Ioc U (2*X) ×ˢ Ioc V (2*X)
  let T (ab : ℕ×ℕ) (p : ℕ) := actualAlpha U ab.1 * actualBeta V ab.2 *
    χ p ((ab.1*ab.2 : ℕ) : ZMod p)
  let G (p : ℕ) (ab : ℕ×ℕ) : Prop := ab.1*ab.2+p=N ∧ ab.1*ab.2<p
  have hz (p : ℕ) :
      (if p<N ∧ N<2*p then ((quadBilinearTail U V) (N-p):ℂ) * χ p ((N-p:ℕ):ZMod p)
        else 0) = ∑ ab∈S, if G p ab then T ab p else 0 := by
    by_cases hq : p<N ∧ N<2*p
    · have hq0 : 0<N-p := by omega
      have hqY : N-p≤2*X := by omega
      rw [ite_eq_left hq,quadBilinearTail,vaughan_last_factors,divisor_pairs_eq U V _ _ hq0 hqY,
        sum_filter,Complex.ofReal_sum,sum_mul]
      apply sum_congr rfl
      intro ab hab
      have hb := (mem_Ioc.mp (mem_product.mp hab).2).1
      have hb' : betaTail V vonMangoldt ab.2 = vonMangoldt ab.2 := by
        unfold betaTail
        rw [afTail_apply,ite_eq_left hb]
      by_cases he : ab.1*ab.2=N-p
      · have hg : G p ab := by dsimp [G]; omega
        rw [ite_eq_left he,ite_eq_left hg]
        simp only [T,actualAlpha,actualBeta,alphaTail,hb',he,Complex.ofReal_mul]
      · have hg : ¬ G p ab := by dsimp [G]; omega
        simp [he,hg]
    · rw [ite_eq_right hq]
      symm
      apply sum_eq_zero
      intro ab hab
      apply ite_eq_right
      have ha := (mem_Ioc.mp (mem_product.mp hab).1).1
      have hb := (mem_Ioc.mp (mem_product.mp hab).2).1
      have hpos := Nat.mul_pos (Nat.zero_lt_of_lt ha) (Nat.zero_lt_of_lt hb)
      dsimp [G]
      omega
  unfold halfRow
  rw [sum_filter]
  calc
    _ = ∑ p∈P, ∑ ab∈S, if G p ab then T ab p else 0 := sum_congr rfl fun p _ => hz p
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ab _
      by_cases hg : N-ab.1*ab.2∈P ∧ ab.1*ab.2 < N-ab.1*ab.2
      · refine (sum_eq_single (N-ab.1*ab.2) ?_ ?_).trans ?_
        · intro p _ hne
          apply ite_eq_right
          dsimp [G]
          omega
        · exact fun hn => (hn hg.1).elim
        · have hg' : G (N-ab.1*ab.2) ab := by dsimp [G]; omega
          simp only [factorTerm,ite_eq_left hg,ite_eq_left hg',T]
      · rw [factorTerm,ite_eq_right hg]
        apply sum_eq_zero
        intro p hp
        apply ite_eq_right
        intro he
        obtain ⟨h1,h2⟩ := he
        have hp' : N-ab.1*ab.2=p := by omega
        exact hg ⟨hp' ▸ hp,by omega⟩

private theorem factor_support (P : Finset ℕ) (X N U V : ℕ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (hN : N≤2*X) (a b : ℕ)
    (hn : factorTerm P N U V χ (a,b) ≠ 0) :
    U<a ∧ a≤2*X ∧ V<b ∧ b≤2*X := by
  by_cases hg : N-a*b∈P ∧ a*b<N-a*b
  · have ha : U<a := by
      by_contra! h
      have hz := tail_convolution_zeta_vanishes U a h (μ : ArithmeticFunction ℝ)
      exact hn (by simp [factorTerm,hg,actualAlpha,alphaTail,hz])
    have hb : V<b := by
      by_contra! h
      have hz : actualBeta V b=0 := by
        unfold actualBeta betaTail
        rw [afTail_apply,ite_eq_right (by omega),Complex.ofReal_zero]
      exact hn (by simp [factorTerm,hg,hz])
    have hc := component_le_product a b (Nat.mul_pos (Nat.zero_lt_of_lt ha) (Nat.zero_lt_of_lt hb))
    exact ⟨ha,by omega,hb,by omega⟩
  · exact (hn (by simp [factorTerm,hg])).elim

private theorem block_as_factors (P : Finset ℕ) (A B N U V : ℕ)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) :
    (∑ ab∈(Ioc A (2*A)) ×ˢ (Ioc B (2*B)), factorTerm P N U V χ ab) =
      natBlock P A B N (actualAlpha U) (actualBeta V) χ := by
  classical
  rw [sum_product,sum_comm]
  unfold natBlock
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases hp : N-a*b∈P
  · by_cases hq : a*b<N-a*b
    · simp [factorTerm,hp,hq]
      ring
    · simp [factorTerm,hp,hq]
  · simp [factorTerm,hp]

private theorem half_blocks (P : Finset ℕ) (X N U V : ℕ) (hU : 1≤U) (hV : 1≤V)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (hN : N≤2*X) :
    halfRow P N χ (quadBilinearTail U V) =
      ∑ i∈range ((2*X).log2+1), ∑ j∈range ((2*X).log2+1),
        natBlock P (2^i) (2^j) N (actualAlpha U) (actualBeta V) χ := by
  classical
  rw [half_factors P X N U V χ hN]
  refine (sum_factor_blocks _ (2*X) _ ?_).trans ?_
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    exact ⟨hU.trans_lt (mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2,
      hV.trans_lt (mem_Ioc.mp h2).1,(mem_Ioc.mp h2).2⟩
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← block_as_factors]
    apply sum_subset
    · intro x hx
      exact mem_product.mpr (mem_filter.mp hx).2
    · intro x hx hnot
      by_contra hn
      obtain ⟨h1,h2,h3,h4⟩ := factor_support P X N U V χ hN x.1 x.2 hn
      exact hnot (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨h1,h2⟩,
        mem_Ioc.mpr ⟨h3,h4⟩⟩,mem_product.mp hx⟩)

private theorem block_empty (P : Finset ℕ) (X N U V A B : ℕ) (χ : (p:ℕ)→DirichletCharacter ℂ p)
    (hN : N≤2*X) (h : ¬(U<2*A ∧ V<2*B ∧ A*B≤2*X)) :
    natBlock P A B N (actualAlpha U) (actualBeta V) χ = 0 := by
  rw [←block_as_factors]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hab
  by_contra hn
  obtain ⟨ha,_,hb,_⟩ := factor_support P X N U V χ hN a b hn
  obtain ⟨ha',hb'⟩ := mem_product.mp hab
  have hprod : A*B≤a*b := Nat.mul_le_mul (mem_Ioc.mp ha').1.le (mem_Ioc.mp hb').1.le
  have hg : N-a*b∈P ∧ a*b<N-a*b := by
    by_contra hh
    exact hn (by simp [factorTerm,hh])
  exact h ⟨ha.trans_le (mem_Ioc.mp ha').2,hb.trans_le (mem_Ioc.mp hb').2,by omega⟩


private theorem global_from_blocks (P : Finset ℕ) (X U V : ℕ) (hU : 1≤U) (hV : 1≤V)
    (χ : (p:ℕ)→DirichletCharacter ℂ p) (hP : ∀ p∈P,0<p) (K : ℝ) (hK : 0≤K)
    (hblock : ∀ A B : ℕ, U<2*A → V<2*B → A*B≤2*X →
      blockEnergy P X A B (fun a => actualAlpha U a.toNat)
        (fun b => actualBeta V b.toNat) χ ≤ K) :
    quadEnergy X (fun N => halfRow P N χ (quadBilinearTail U V)) ≤
      (((2*X).log2 + 1 : ℕ):ℝ)^4*K := by
  let I := Ioc X (2*X)
  let J := range ((2*X).log2+1)
  let F (N : ℕ) (ij : ℕ×ℕ) :=
    natBlock P (2^ij.1) (2^ij.2) N (actualAlpha U) (actualBeta V) χ
  have he (N : ℕ) (hN : N∈I) :
      halfRow P N χ (quadBilinearTail U V) =
        ∑ ij∈J×ˢ J, F N ij := by
    rw [half_blocks P X N U V hU hV χ (mem_Ioc.mp hN).2,sum_product]
  have hbounded : ∀ ij∈J×ˢ J, (∑ N∈I, ‖F N ij‖^2) ≤ K := by
    intro ij _
    by_cases hh : U<2*2^ij.1 ∧ V<2*2^ij.2 ∧ (2^ij.1)*(2^ij.2)≤2*X
    · exact (block_eq_nat P X (2^ij.1) (2^ij.2) (actualAlpha U) (actualBeta V)
        χ hP).symm.le.trans (hblock _ _ hh.1 hh.2.1 hh.2.2)
    · have hz : (∑ N∈I, ‖F N ij‖^2) = 0 := by
        apply sum_eq_zero
        intro N hN
        have h : F N ij = 0 := block_empty P X N U V _ _ χ (mem_Ioc.mp hN).2 hh
        simp [h]
      rwa [hz]
  calc
    _ = ∑ N∈I, ‖∑ ij∈J×ˢ J, F N ij‖^2 := sum_congr rfl fun N hN =>
      congrArg (fun z : ℂ => ‖z‖^2) (he N hN)
    _ ≤ _ := (combine_block_energy I (J×ˢ J) F K hbounded).trans_eq (by
      simp only [card_product,J,card_range,Nat.cast_mul]; ring)

theorem typeII_energy_bound :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X R : ℕ, X₀ ≤ X → X ≤ 4 * R → R ≤ 2 * X →
        ∀ P : Finset ℕ, P ⊆ Finset.Ioc R (2 * R) →
          (∀ p ∈ P, p.Prime) →
          ∀ χ : (p : ℕ) → DirichletCharacter ℂ p,
            (∀ p ∈ P, χ p ≠ 1) →
            (∀ p ∈ P, ∀ x : ZMod p, ‖χ p x‖ ≤ 1) →
            quadEnergy X (fun N => halfRow P N χ (quadBilinearTail (quadCutoff X) (quadCutoff X))) ≤
              C * (X : ℝ) ^ (3 - δ) := by
  let θ : ℝ := 1/16000000
  let τ : ℝ := 1/4000000
  obtain ⟨C,hC,hblock⟩ := dyadic_saving
  obtain ⟨D,hD,hcoeff⟩ := typeII_coefficients_small θ (by norm_num [θ])
  obtain ⟨E,hE,hlog⟩ := dyadic_log_four_small τ (by norm_num [τ])
  refine ⟨E*C*D^4,1/2000000,by positivity,by norm_num,by norm_num,4,le_rfl,?_⟩
  intro X R hX4 _ hR P hP hprime χ hn _
  have hX : 1≤X := by omega
  let U := quadCutoff X
  let W : ℝ := D*(X:ℝ)^θ
  let K : ℝ := C*W^4*(X:ℝ)^(3-(1:ℝ)/1000000)
  have hx : (1:ℝ)≤X := by exact_mod_cast hX
  have hx0 : (0:ℝ)<X := zero_lt_one.trans_le hx
  have hU : 1≤U := by
    unfold U quadCutoff
    exact Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0:ℝ)≤(1:ℝ)/100))
  have hUtop : (X:ℝ)^((1:ℝ)/100)<(U:ℝ)+1 := Nat.lt_floor_add_one _
  have hW : 0<W := by dsimp [W]; positivity
  have hh : quadEnergy X (fun N => halfRow P N χ (quadBilinearTail U U)) ≤
      (((2*X).log2 + 1 : ℕ):ℝ)^4*K := by
    apply global_from_blocks P X U U hU hU χ (fun p hp => (hprime p hp).pos) K (by dsimp [K]; positivity)

    intro A B hUA hUB hAB
    have hA : 0<A := by omega
    have hB : 0<B := by omega
    have hAx : A≤2*X := (by simpa using Nat.mul_le_mul_left A hB : A≤A*B).trans hAB
    have hBx : B≤2*X := (by simpa using Nat.mul_le_mul_right B hA : B≤A*B).trans hAB
    have hAa : (X:ℝ)^((1:ℝ)/100)≤2*(A:ℝ) := hUtop.le.trans (by exact_mod_cast hUA)
    have hBb : (X:ℝ)^((1:ℝ)/100)≤2*(B:ℝ) := hUtop.le.trans (by exact_mod_cast hUB)
    apply hblock P X R A B (fun a => actualAlpha U a.toNat) (fun b => actualBeta U b.toNat) χ W
      hP hR hprime hn hX4 hA hB (by exact_mod_cast hAB) hAa hBb hW
    · intro a ha
      have ha' := mem_Icc.mp ha
      have han : 0<a.toNat := by omega
      have haX : a.toNat≤4*X := by omega
      simpa only [actualAlpha,alphaTail,Complex.norm_real,Real.norm_eq_abs] using
        (hcoeff X U U a.toNat 0 hX han haX (by omega)).1
    · calc
        _ ≤ ∑ _b∈dyadic B, W^2 := by
          apply sum_le_sum
          intro b hb
          have hbn : b.toNat≤4*X := by have := mem_Icc.mp hb; omega
          have hbnd : ‖actualBeta U b.toNat‖ ≤ W := by
            simpa only [actualBeta,betaTail,Complex.norm_real,Real.norm_eq_abs] using
              (hcoeff X U U 1 b.toNat hX (by decide) (by omega) hbn).2
          exact pow_le_pow_left₀ (norm_nonneg _) hbnd _
        _ = _ := by rw [sum_const,nsmul_eq_mul,typeII_dyadic_card]
  calc
    _ ≤ _ := hh
    _ ≤ (E*(X:ℝ)^τ)*K := mul_le_mul_of_nonneg_right (hlog X hX) (by dsimp [K]; positivity)
    _ = _ := by
      have hWp : W^4 = D^4*(X:ℝ)^(θ*(4:ℝ)) := by
        unfold W
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        norm_num
      unfold K
      rw [hWp]
      calc
        _ = (E*C*D^4)*(((X:ℝ)^τ*(X:ℝ)^(θ*(4:ℝ)))*(X:ℝ)^(3-(1:ℝ)/1000000)) := by ring
        _ = _ := by
          rw [←Real.rpow_add hx0, ←Real.rpow_add hx0]
          congr 2
          norm_num [θ,τ]

end
end QuadSignTypeII
