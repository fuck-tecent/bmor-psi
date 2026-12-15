import Mathlib
import Conjectures.Goldbach.F2tChar2StrongGoldbach
import Mathlib.Tactic.ClearExcept

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/

namespace SuperPolyChar2.Gap
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part46l4 Part46l5 Part47e Part53HayesUnits Part53RaySeries
open Part53RayPolynomial Part53RayEuler Part53RayPrime Part53AdditiveVaughanArithmetic Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

abbrev Jet (K : Type*) [Field K] (g : ℕ) := ↥(oneUnits (K:=K) g)

def jet (g : ℕ) (F : K[X]) : Jet K g :=
  if h : F.Monic then reverseUnit g h else 1

lemma jet_mul {F G : K[X]} (g : ℕ) (hf : F.Monic) (hg : G.Monic) :
    jet g (F*G) = jet g F * jet g G := by
  rw [jet,jet,jet,dite_eq_left (hf.mul hg),dite_eq_left hf,dite_eq_left hg,reverseUnit_mul]

lemma jet_coeff {F : K[X]} {g n : ℕ} (hf : F.Monic) (hd : F.natDegree = n)
    (hgn : g ≤ n) (i : Fin g) :
    wildTopEquiv K g (jet g F) i = F.coeff (n - (i.val+1)) := by
  rw [jet, dite_eq_left hf]
  change wildDigits (((reverseUnit g hf).val : (Trunc K g)ˣ) : Trunc K g) i.succ = _
  rw [reverseUnit_coe,wildDigits_mk,coeff_reverse,hd,Fin.val_succ,revAt_le (by omega : i.val+1≤n)]

lemma jet_eq_iff {F G : K[X]} {g n : ℕ} (hf : F.Monic) (hd : F.natDegree = n)
    (hg : G.Monic) (he : G.natDegree = n) (hgn : g ≤ n) :
    jet g F = jet g G ↔ (F-G).degree < ((n-g : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro e j hj
    rw [coeff_sub, sub_eq_zero]
    rcases lt_trichotomy j n with h|h|h
    · let i : Fin g := ⟨n-j-1,by omega⟩
      have hh := congrArg (fun u => wildTopEquiv K g u i) e
      rw [jet_coeff hf hd hgn,jet_coeff hg he hgn] at hh
      rwa [show n - (i.val+1) = j by dsimp only [i]; omega] at hh
    · rw [h,← hd,coeff_natDegree,hd,← he,coeff_natDegree]
      exact hf.trans hg.symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
  · intro h
    apply (wildTopEquiv K g).injective
    funext i
    rw [jet_coeff hf hd hgn,jet_coeff hg he hgn,← sub_eq_zero,← coeff_sub]
    exact h _ (by omega)

lemma monic_add_lt {F G : K[X]} {n : ℕ} (hf : F.Monic) (hd : F.natDegree = n)
    (hg : G.degree < (n : WithBot ℕ)) :
    (F+G).Monic ∧ (F+G).natDegree = n := by
  have h : G.degree < F.degree := by rwa [degree_eq_natDegree hf.ne_zero,hd]
  exact ⟨hf.add_of_left h, (natDegree_add_eq_left_of_degree_lt h).trans hd⟩

lemma low_sub_X {F : K[X]} {n : ℕ} (hf : F.Monic) (hd : F.natDegree = n) :
    (F-X^n).degree < (n : WithBot ℕ) := by
  simpa only [Nat.sub_zero] using
    (jet_eq_iff (g:=0) hf hd (monic_X_pow n) (natDegree_X_pow _) (Nat.zero_le n)).mp
      ((wildTopEquiv K 0).injective (Subsingleton.elim _ _))

def requested (g n : ℕ) (H : K[X]) := jet g (H + X^(n-g))

lemma requested_iff {H G : K[X]} {g n : ℕ} (hg : 0 < g) (hgn : g ≤ n)
    (hm : H.Monic) (hd : H.natDegree = n) (gm : G.Monic) (gd : G.natDegree = n) :
    jet g G = requested g n H ↔ (G-H).Monic ∧ (G-H).natDegree = n-g := by
  have hx : (X^(n-g) : K[X]).degree < (n : WithBot ℕ) := by
    rw [degree_X_pow, Nat.cast_lt]; omega
  obtain ⟨h₁,h₂⟩ := monic_add_lt hm hd hx
  rw [requested, jet_eq_iff gm gd h₁ h₂ hgn,←sub_sub]
  constructor
  · intro h
    have he := monic_add_lt (monic_X_pow (n-g)) (natDegree_X_pow _) h
    simpa only [add_sub_cancel] using he
  · rintro ⟨f,d⟩
    exact low_sub_X f d

variable [Fintype K]
def cylinder (r : ℕ) {g : ℕ} (a : Jet K g) :=
  (monics K r).filter fun F => jet g F = a

lemma reflect_sum {H : K[X]} {g n : ℕ} {A : Type*} [AddCommMonoid A]
    (hg : 0 < g) (hgn : g ≤ n) (hm : H.Monic) (hd : H.natDegree = n) (f : K[X] → A) :
    (∑ F ∈ monics K (n-g), f (F+H)) = ∑ G ∈ cylinder n (requested g n H), f G := by
  refine sum_nbij' (fun F => F+H) (fun G => G-H) ?_ ?_ (fun _ _ => add_sub_cancel_right _ _)
    (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)
  · intro F hF
    obtain ⟨fm,fd⟩ := mem_monic_layer.mp hF
    have flt : F.degree < (n : WithBot ℕ) := by
      rw [degree_eq_natDegree fm.ne_zero,fd,Nat.cast_lt]; omega
    rw [add_comm]
    obtain ⟨gm,gd⟩ := monic_add_lt hm hd flt
    refine mem_filter.mpr ⟨mem_monic_layer.mpr ⟨gm,gd⟩,(requested_iff hg hgn hm hd gm gd).mpr ?_⟩
    rw [add_sub_cancel_left]
    exact ⟨fm,fd⟩
  · intro G hG
    obtain ⟨gm,gd⟩ := mem_monic_layer.mp (mem_filter.mp hG).1
    exact mem_monic_layer.mpr ((requested_iff hg hgn hm hd gm gd).mp (mem_filter.mp hG).2)

omit [Fintype K] in
theorem jet_point_iff {g : ℕ} {M A : K[X]} (ha : IsCoprime A M)
    {n : ℕ} (P : MonicDegK K n) (a : Jet K g) :
    point M g n P = some (((Part46l4.unit_mk_iff M A).mpr ha).unit,a) ↔
      M ∣ P.val-A ∧ jet g P.val=a := by
  let hA := (Part46l4.unit_mk_iff M A).mpr ha
  by_cases hx : IsUnit (AdjoinRoot.mk M P.val)
  · have hu : hx.unit = hA.unit ↔ M ∣ P.val-A := by
      constructor
      · intro e
        exact AdjoinRoot.mk_eq_mk.mp (by rw [← hx.unit_spec, ← hA.unit_spec, e])
      · intro e
        exact Units.ext (by rw [hx.unit_spec,hA.unit_spec]; exact AdjoinRoot.mk_eq_mk.mpr e)
    simp only [point, dite_eq_left hx, Option.some.injEq, Prod.mk.injEq,
      jet,dite_eq_left P.prop.1]
    exact and_congr hu Iff.rfl
  · simp only [point, dite_eq_right hx, reduceCtorEq, false_iff]
    exact fun he => hx ((AdjoinRoot.mk_eq_mk.mpr he.1).symm ▸ hA)

variable [CharP K 2]
noncomputable local instance gapFintypeMonic (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance gapFintypeLT (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (degreeLT L i) := fintypeDegreeLTK L i
variable {M A : K[X]} {r g : ℕ}
omit [CharP K 2] in
theorem jetRay_principal_error (g : ℕ) (hm : M.Monic) (hr : 0<r) :
    ‖(rayWeight M g (1 : Ray M g →* ℂ)).trace r - (qK K:ℂ)^r‖ ≤ M.natDegree := by
  have hmass : (∑ F∈monics K r,(mangoldt F:ℂ)) = (qK K:ℂ)^r := by
    exact_mod_cast Part64.mangoldt_monic_total (K:=K) hr
  rw [← hmass, Part64.monicWeight_trace_mangoldt, ← sum_sub_distrib]
  have he :
      (∑ F∈monics K r, ((mangoldt F:ℂ)*valueOnMonics (rayWeight M g 1) F-(mangoldt F:ℂ))) =
        -(∑ F∈monics K r, if IsCoprime F M then 0 else (mangoldt F:ℂ)*1) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro F hF
    rw [valueOnMonics, dite_eq_left (mem_monic_layer.mp hF).1]
    change ((mangoldt F:ℂ)*rayValue M g 1 F (mem_monic_layer.mp hF).1-(mangoldt F:ℂ)) = _
    rw [Part53RayPrincipal.value_one]
    by_cases hc : IsCoprime F M <;> simp [hc]
  rw [he, norm_neg]
  exact Part64.mangoldt_nonunit_phase_bound hm.ne_zero r (fun _ => 1) (fun _ => by simp)

theorem jetRay_nonprincipal (hm : M.Monic) (χ : Ray M g →* ℂ)
    (hχ : ∃ g, χ g ≠ 1) (hr : 0<r) :
    ‖(rayWeight M g χ).trace r‖ ≤ ((M.natDegree:ℝ)+g-1)*(Real.sqrt (qK K))^r := by
  exact
    (hayesSqrtRoots_charTwo K).trace_bound hm χ hχ hr

/-- The main term of the actual finite-plus-infinite progression.
No loss depending on the number of characters, repeated modulus
factors, or the chosen trace is paid. -/
theorem jet_mangoldt_AP (hm : M.Monic) (ha : IsCoprime A M) (hr : 0<r) (hg : 0 < g) (hgr : g ≤ r) (a : Jet K g) :
    |(∑ F∈cylinder r a, if M∣F-A then (mangoldt F:ℝ) else 0) -
      (qK K:ℝ)^(r-g) / (residueUnitCount M:ℝ)| ≤
      ((M.natDegree:ℝ)+g-1)*(Real.sqrt (qK K))^r := by
  let : Fintype (AdjoinRoot M) := residueFintype hm
  let : Fintype (Trunc K g) := residueFintype ((monic_X (R:=K)).pow _)
  let : Fintype (Ray M g) := Fintype.ofFinite _
  let C := MulChar (Ray M g) ℂ
  let : Fintype C := Fintype.ofFinite _
  let u : Ray M g := ⟨((Part46l4.unit_mk_iff M A).mpr ha).unit,a⟩
  let N := Nat.card (Ray M g)ˣ
  let P₀ := (qK K:ℂ)^r
  let B : ℝ := ((M.natDegree:ℝ)+g-1)*(Real.sqrt (qK K))^r
  let L : ℝ := ∑ F∈cylinder r a, if M∣F-A then (mangoldt F:ℝ) else 0
  let w (χ : C) : ℂ := χ u⁻¹
  let T (χ : C) : ℂ := (rayWeight M g χ.toMonoidHom).trace r
  let R (χ : C) : ℂ := T χ - if χ=1 then P₀ else 0
  have hT (χ : C) : T χ =
      ∑ F : MonicDegK K r, (mangoldt F.val:ℂ)*((point M g r F).elim 0 χ) := by
    dsimp only [T]
    rw [Part64.monicWeight_trace_mangoldt, monics, sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro F _
    rw [valueOnMonics, dite_eq_left F.prop.1]
    change (mangoldt F.val:ℂ)*(point M g F.val.natDegree ⟨F.val,F.prop.1,rfl⟩).elim 0 χ =
      (mangoldt F.val:ℂ)*(point M g r F).elim 0 χ
    rcases F with ⟨_,_,rfl⟩
    rfl
  have orth (F : MonicDegK K r) :
      (∑ χ : C, w χ*((point M g r F).elim 0 χ)) =
        if point M g r F=some u then (N:ℂ) else 0 := by
    cases eq : point M g r F with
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
          (∑ χ : C, w χ*((point M g r F).elim 0 χ)) := by
            apply sum_congr rfl
            intro F _
            rw [mul_sum]
            apply sum_congr rfl
            intro χ _
            ring
      _ = _ := by
        simp_rw [orth]
        dsimp only [u]
        simp_rw [jet_point_iff ha]
        dsimp only [L]
        rw [cylinder, sum_filter, Complex.ofReal_sum, monics,
          sum_image Subtype.val_injective.injOn, mul_sum]
        apply sum_congr rfl
        intro F _
        by_cases hF : jet g F.val=a <;> by_cases hmod : M∣F.val-A <;>
          simp [hF,hmod,mul_comm]
  have hw (χ : C) : ‖w χ‖=1 := by
    dsimp only [w]
    have hp : χ u⁻¹ ^ Fintype.card (Ray M g) = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one hp Fintype.card_pos.ne'
  have hone : (1:C).toMonoidHom = (1 : Ray M g →* ℂ) := by
    ext g
    exact MulChar.one_apply ⟨⟨g,g⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩,rfl⟩
  have hbase : ‖T 1 - P₀‖ ≤ (M.natDegree:ℝ) := by
    dsimp only [T, P₀]
    rw [hone]
    exact jetRay_principal_error g hm hr
  have sq1 : 1 ≤ Real.sqrt (qK K) :=
    Real.one_le_sqrt.mpr (by linarith [qK_cast_ge_two (K:=K)])
  have hR (χ : C) : ‖R χ‖ ≤ B := by
    by_cases hχ : χ=1
    · subst χ
      dsimp only [R]
      rw [ite_eq_left rfl]
      have ge : (M.natDegree:ℝ) ≤ M.natDegree + (g:ℝ) - 1 := by
        have : (1:ℝ) ≤ g := by exact_mod_cast hg
        linarith
      exact (hbase.trans ge).trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans ge) (one_le_pow₀ sq1))
    · dsimp only [R]
      rw [ite_eq_right hχ, sub_zero]
      apply jetRay_nonprincipal hm _ _ hr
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
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (Ray M g) ℂ
  have hnorm : ‖(N:ℂ)*(L:ℂ)-P₀‖≤(N:ℝ)*B := by
    rw [← he]
    calc
      _ ≤ ∑ χ : C, ‖w χ*R χ‖ := norm_sum_le ..
      _ ≤ ∑ _χ : C, B := sum_le_sum fun χ _ => by rw [norm_mul,hw,one_mul]; exact hR χ
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,hc]
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.card_pos (α:=(Ray M g)ˣ)
  have hNz : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have facN : N = (qK K)^g*(residueUnitCount M) := by
    let e : (Ray M g)ˣ ≃ Ray M g :=
      ⟨Units.val,fun g => ⟨g,g⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩,
        fun _ => Units.ext rfl,fun _ => rfl⟩
    dsimp only [N]
    rw [Nat.card_congr e]
    change Nat.card ((AdjoinRoot M)ˣ × oneUnits (K:=K) g) = _
    rw [Nat.card_prod,wild_top_card,Nat.card_eq_fintype_card (α:=K),
      residue_unit_count_eq_card_units hm,mul_comm]; rfl
  have fac : P₀ = (N:ℂ)*((qK K:ℂ)^(r-g)/(residueUnitCount M:ℂ)) := by
    dsimp only [P₀]
    rw [facN,Nat.cast_mul,Nat.cast_pow]
    have hu : (residueUnitCount M:ℂ)≠0 := by
      intro h
      exact hNz (by rw [facN,Nat.cast_mul,h,mul_zero])
    calc
      _ = (qK K:ℂ)^g*(qK K:ℂ)^(r-g) := by rw [← pow_add, Nat.add_sub_of_le hgr]
      _ = _ := by field_simp [hu]
  rw [fac, ← mul_sub, norm_mul,Complex.norm_natCast] at hnorm
  have H := le_of_mul_le_mul_left hnorm hN
  change ‖L-(qK K:ℝ)^(r-g)/(residueUnitCount M:ℝ)‖ ≤ B
  rw [← Complex.norm_real]
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast] using H

/-- Adding the true coprimality gate costs only the prime powers of H;
it does not increase the modulus seen by the joint ray. -/
theorem jet_mangoldt_AP_gated {H : K[X]} (hH : H≠0) (hm : M.Monic)
    (ha : IsCoprime A M) (hr : 0<r) (hg : 0 < g) (hgr : g ≤ r) (a : Jet K g) :
    |(∑ F∈cylinder r a, if IsCoprime H F ∧ M∣F-A then (mangoldt F:ℝ) else 0) -
      (qK K:ℝ)^(r-g)/(residueUnitCount M:ℝ)| ≤
      ((M.natDegree:ℝ)+g-1)*(Real.sqrt (qK K))^r + H.natDegree := by
  let L := ∑ F∈cylinder r a, if M∣F-A then (mangoldt F:ℝ) else 0
  let G := ∑ F∈cylinder r a, if IsCoprime H F ∧ M∣F-A then (mangoldt F:ℝ) else 0
  let f (F : K[X]) : ℂ := if M∣F-A ∧ jet g F=a then 1 else 0
  have eq :
      ((L-G:ℝ):ℂ) =
        ∑ F∈monics K r, if IsCoprime F H then 0 else (mangoldt F:ℂ)*f F := by
    dsimp only [L,G]
    rw [← sum_sub_distrib,cylinder,sum_filter,Complex.ofReal_sum]
    apply sum_congr rfl
    intro F _
    rw [show IsCoprime H F ↔ IsCoprime F H from isCoprime_comm]
    by_cases h : IsCoprime F H <;> by_cases e : M∣F-A <;>
      by_cases t : jet g F=a <;> simp [h,e,t,f]
  have h := Part64.mangoldt_nonunit_phase_bound hH r f (fun F => by dsimp only [f]; split <;> simp)
  rw [← eq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
  change |G-(qK K:ℝ)^(r-g)/(residueUnitCount M:ℝ)| ≤ _
  exact (abs_sub_le _ L _).trans ((add_le_add h (jet_mangoldt_AP hm ha hr hg hgr a)).trans_eq (add_comm _ _))

omit [Fintype K] [CharP K 2] in
private theorem reflected_coprime {H F : K[X]} :
    IsCoprime H (F+H) ↔ IsCoprime H F := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a+b,b,by linear_combination h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a-b,b,by linear_combination h⟩

/-- D divides the degree-(n-g) short polynomial: equivalent to the
actual reflected residue class H on the fixed jet layer. -/
theorem gap_reflected_AP {n : ℕ} (hg : 0<g) (hgn : g ≤ n) {H D : K[X]} (hH : H.Monic)
    (dH : H.natDegree=n) (hD : D.Monic) (hc : IsCoprime D H) :
    |(∑ F∈monics K (n-g), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) -
      (qK K:ℝ)^(n-g)/(residueUnitCount D:ℝ)| ≤
      ((D.natDegree:ℝ)+g-1)*(Real.sqrt (qK K))^n + H.natDegree := by
  let f (G : K[X]) : ℝ := if IsCoprime H G ∧ D∣G-H then (mangoldt G:ℝ) else 0
  have eq :
      (∑ F∈monics K (n-g), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) =
      ∑ F∈monics K (n-g), f (F+H) := by
    apply sum_congr rfl
    intro F _
    unfold f
    rw [reflected_coprime, add_sub_cancel_right]
  rw [eq, reflect_sum hg hgn hH dH f]
  exact jet_mangoldt_AP_gated hH.ne_zero hD hc.symm (by omega) hg hgn (requested g n H)

omit [CharP K 2] in
/-- Complementary Ch2 rows with nonreduced finite residue contribute
zero pointwise, not an additional progression error. -/
theorem gap_reflected_nonunit {n : ℕ} {H D : K[X]} (hc : ¬ IsCoprime D H) :
    (∑ F∈monics K (n-g), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) = 0 := by
  apply sum_eq_zero
  intro F _
  rw [ite_eq_right]
  exact fun h => hc (h.1.of_isCoprime_of_dvd_right h.2).symm


end
end SuperPolyChar2.Gap
