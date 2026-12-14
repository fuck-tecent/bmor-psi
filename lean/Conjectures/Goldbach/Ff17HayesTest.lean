import Mathlib
import Conjectures.Goldbach.FqMonicThreeIrreducibles.ClosingGeometryPart2

open Polynomial FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped Classical
namespace Test17
noncomputable section
abbrev K := ZMod 2
abbrev F := K[X]
def top (p : F) (i : ℕ) := if i ≤ p.natDegree then p.coeff (p.natDegree-i) else 0
def mon (k : ℕ) (v : Fin k → K) : F :=
  X^k + ∑ i : Fin k, C (v i) * X^i.val

theorem weighted {I G : Type} [CommGroup G] [Fintype G] (s : Finset I)
    (ρ : I → G) (w : I → ℂ) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖∑ p ∈ s, w p * (χ (ρ p) : ℂ)‖ ≤ E) :
    ‖(∑ p ∈ s, w p * f (ρ p)) - (∑ p ∈ s, w p) * ((∑ x, f x) / (Fintype.card G : ℂ))‖ ≤
      E * Real.sqrt (Fintype.card G) := by
  let a : G → ℂ := fun x => ∑ p ∈ s, if ρ p = x then w p else 0
  have hm (χ : G →* ℂˣ) (hne : χ ≠ 1) : ‖rayMoment a χ‖ ≤ E := by
    unfold rayMoment a
    rw [pushforward_testing]
    exact h χ hne
  have ht := centered_sq_le_analytic_energy a f E hE hm
  have hu : Nat.card {χ : G →* ℂˣ // coefficient f χ ≠ 0} ≤ Fintype.card G := by
    have hh := card_support_le_quotient (⊥ : Subgroup G) f 1 (by
      intro x y
      have hy : (y:G) = 1 := y.property
      simp [hy])
    exact hh.trans (by simpa [Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_surjective (QuotientGroup.mk' (⊥ : Subgroup G) ) (QuotientGroup.mk'_surjective _))
  have hv : (∑ x, ‖f x‖^2) ≤ (Fintype.card G : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun x => ‖f x‖^2) (g := fun _ => (1:ℝ)^2)
      (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2)
  have ha : ∑ x, a x = ∑ p ∈ s, w p := by
    simpa [a] using pushforward_testing s ρ w (fun _ => (1:ℂ))
  have hpos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : ‖centered a f‖ ≤ E * Real.sqrt (Fintype.card G) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hpos.le]
    apply (mul_le_mul_iff_right₀ hpos).mp
    refine ht.trans ?_
    rw [mul_comm (Fintype.card G : ℝ)]
    gcongr
  unfold centered at hb
  rw [ha, mul_div_assoc] at hb
  unfold a at hb
  rw [pushforward_testing] at hb
  exact hb

theorem sumMon (n : ℕ) (w : F → ℂ) :
    ∑ v : Fin n → K, w (mon n v) = ∑ p ∈ monicDegreePolys K n, w p := by
  let := monicDegreeFintype K n
  let e := ((monicEquivDegreeLT (R := K) n).trans (degreeLTEquiv K n).toEquiv).symm
  unfold monicDegreePolys
  rw [Finset.sum_map]
  refine Eq.trans ?_ (e.sum_comp (fun p => w p.val))
  apply Finset.sum_congr rfl
  intro v _
  change w (mon n v) = w (X^n + ∑ i : Fin n, monomial i.val (v i))
  simp only [mon, C_mul_X_pow_eq_monomial]

theorem tRev (p : F) (i : ℕ) : top p i = p.reverse.coeff i := by
  rw [coeff_reverse, top]
  split
  · rw [revAt_le (by assumption)]
  · rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

abbrev H (g : F) (a : ℕ) := (AdjoinRoot g)ˣ × unitsAt K a
theorem factor (g : F) (a : ℕ) (f : F → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (he : ∀ x y : F, x ≠ 0 → y ≠ 0 → g ∣ x-y →
      (∀ i, 1 ≤ i → i ≤ a → top x i = top y i) → f x = f y) :
    ∃ b : H g a → ℂ, (∀ h, ‖b h‖ ≤ 1) ∧ ∀ p : GoodPolynomial K g,
      b (mixedRayAt K a g p) = f p.val := by
  let ρ := mixedRayAt K a g
  let b := fun h => if hx : ∃ p, ρ p = h then f hx.choose.val else 0
  refine ⟨b, fun h => ?_, fun p => ?_⟩
  · dsimp [b]; split
    · apply hf
    · simp
  have hx : ∃ q, ρ q = ρ p := ⟨p,rfl⟩
  change b (ρ p) = _
  rw [show b (ρ p) = f hx.choose.val by unfold b; rw [dite_eq_left hx]]
  let q := hx.choose
  have hq : ρ q = ρ p := hx.choose_spec
  apply he _ _ q.property.1.ne_zero p.property.1.ne_zero
  · have ht := congrArg (fun u : H g a => (u.1 : AdjoinRoot g)) hq
    simp only [ρ,mixedRayAt,residueUnit_val] at ht
    exact AdjoinRoot.mk_eq_mk.mp ht
  intro i _ hi
  have ht := congrArg (fun u : H g a => (u.2.val : TruncAt K a)) hq
  simp only [ρ,mixedRayAt,reciprocalAt_val] at ht
  rw [tRev,tRev,←coeff_classAt K a i hi, ht, coeff_classAt K a i hi]

theorem monic2 (g : F) (hg : g ≠ 0) : g.Monic := by
  have h : ∀ x : K, x ≠ 0 → x = 1 := by decide
  exact h _ (leadingCoeff_ne_zero.mpr hg)

theorem goodExists (g : F) (hg : g.Monic) (a : ℕ) :
    ((monicDegreePolys K (g.natDegree+a)).filter (fun p => IsCoprime p g)).Nonempty := by
  by_cases h : g.natDegree+a = 0
  · exact ⟨1, Finset.mem_filter.mpr ⟨(mem_monicDegreePolys_iff ..).mpr
      ⟨monic_one,by simp [h]⟩,isCoprime_one_left⟩⟩
  let x : F := g * X^a + 1
  have dx : x.natDegree = g.natDegree+a := by
    have dd : (g * X^a).natDegree = g.natDegree+a := by
      rw [natDegree_mul hg.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    exact (natDegree_add_eq_left_of_natDegree_lt (by rw [dd, natDegree_one]; omega)).trans dd
  have nx : x ≠ 0 := fun hz => h (by rw [←dx,hz,natDegree_zero])
  refine ⟨x, Finset.mem_filter.mpr ⟨(mem_monicDegreePolys_iff ..).mpr ⟨monic2 x nx,dx⟩,?_⟩⟩
  exact ⟨1,-X^a, by dsimp [x]; ring⟩

theorem proper (n : ℕ) (hn : 0 < n) (w : F → ℂ) (hw : ∀ p, ‖w p‖ ≤ 1) :
    ‖(∑ p ∈ monicDegreePolys K n, if Irreducible p then (n : ℂ)*w p else 0) -
      (∑ p ∈ monicDegreePolys K n, (polyMangoldt K p : ℂ) * w p)‖ ≤
      2 * (2:ℝ)^(n/2) := by
  have hb := (properPower_mass_lt_two K n hn).le
  rw [Nat.card_eq_fintype_card,ZMod.card,Finset.sum_filter] at hb
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ monicDegreePolys K n, ((if ¬Irreducible p then polyMangoldt K p else 0 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hd := (mem_monicDegreePolys_iff K n p).mp hp
      by_cases hi : Irreducible p
      · simp [hi,polyMangoldt_eq_natDegree_of_irreducible hd.1 hi,hd.2]
      · simp only [hi,not_false_eq_true, ↓reduceIte,zero_sub,norm_neg,norm_mul,Complex.norm_natCast]
        exact mul_le_of_le_one_right (by positivity) (hw p)
    _ ≤ _ := by exact_mod_cast hb

theorem sizes (g : F) (hg : g.Monic) (a : ℕ) [Fintype (AdjoinRoot g)ˣ] :
    (Fintype.card (H g a) : ℝ) ≤ (2:ℝ)^(g.natDegree+a) := by
  have : Finite (AdjoinRoot g) := Finite.of_equiv (Fin g.natDegree→K)
    (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
  have hu := Nat.card_le_card_of_injective (fun u:(AdjoinRoot g)ˣ => (u:AdjoinRoot g)) Units.val_injective
  rw [card_residue_eq K g hg] at hu
  have hn : Nat.card (H g a) ≤ Nat.card K^(g.natDegree+a) := by
    rw [show Nat.card (H g a)=Nat.card (AdjoinRoot g)ˣ * Nat.card (unitsAt K a) from Nat.card_prod _ _,
      cardinalAt,pow_add]
    exact Nat.mul_le_mul_right _ hu
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card] at hn
  exact_mod_cast hn

def vecs (g : F) (r : ℕ) :=
  Finset.univ.filter (fun v : Fin r → K => IsCoprime (mon r v) g)

theorem vecs_sum (g : F) (r : ℕ) (f : F → ℂ) :
    ∑ v ∈ vecs g r, f (mon r v) = ∑ p ∈ goodDegree K g r, f p.val := by
  rw [sum_good_degree,vecs,Finset.sum_filter,Finset.sum_filter]
  exact sumMon r (fun p => if IsCoprime p g then f p else 0)

theorem average (g : F) (hg : g.Monic) (a : ℕ) [Fintype (AdjoinRoot g)ˣ]
    (f : F → ℂ) (b : H g a → ℂ) (hb : ∀ h, ‖b h‖ ≤ 1)
    (hfb : ∀ p : GoodPolynomial K g, b (mixedRayAt K a g p) = f p.val)
    (hz : ∀ χ : H g a →* ℂˣ, χ ≠ 1 →
      ∑ p ∈ goodDegree K g (g.natDegree+a), (χ (mixedRayAt K a g p) : ℂ) = 0) :
    let r := g.natDegree+a
    (∑ v ∈ vecs g r, f (mon r v)) / ((vecs g r).card : ℂ) =
      (∑ x, b x) / (Fintype.card (H g a) : ℂ) := by
  intro r
  let T := goodDegree K g r
  have den : ((vecs g r).card : ℂ) = ∑ _p ∈ T, (1:ℂ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using vecs_sum g r (fun _ => 1)
  have hne : ((vecs g r).card : ℂ) ≠ 0 := by
    have hh := vecs_sum g r (fun _ => 1)
    rw [sum_good_degree K g r (fun _ => (1:ℂ))] at hh
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    rw [hh]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (goodExists g hg a)).ne'
  have bound := weighted T (mixedRayAt K a g) (fun _ => 1) b hb 0 le_rfl
    (fun χ hχ => by simp only [one_mul]; rw [hz χ hχ]; simp)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at bound
  rw [div_eq_iff hne,mul_comm _ ((vecs g r).card : ℂ),den,vecs_sum]
  simpa only [one_mul,hfb] using bound

theorem avgNorm {G : Type} [Fintype G] [Nonempty G] (b : G → ℂ) (hb : ∀ h, ‖b h‖ ≤ 1) :
    ‖(∑ h, b h) / (Fintype.card G : ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Fintype.card_pos),one_mul]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun x => ‖b x‖) (g := fun _ => (1:ℝ))
    (fun x _ => hb x)

theorem pay (l r d : ℕ) (hl : 1 ≤ l) (hr : r ≤ l) (hd : d ≤ r) :
    2 * (2:ℝ)^(l/2) + (((r-1:ℕ):ℝ) * Real.sqrt (2^l) * Real.sqrt (2^r) + 2*d) ≤
      5 * (l:ℝ) * Real.sqrt (2^(l+r)) := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hc : ((r-1:ℕ):ℝ) ≤ l := by exact_mod_cast (show r-1 ≤ l by omega)
  have hd' : (d:ℝ) ≤ l := by exact_mod_cast hd.trans hr
  have hs : (2:ℝ)^(l/2) ≤ Real.sqrt (2^(l+r)) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht : 1 ≤ Real.sqrt ((2:ℝ)^(l+r)) :=
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hs
  rw [mul_assoc (((r-1:ℕ):ℝ)),←Real.sqrt_mul (by positivity),←pow_add]
  nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ Real.sqrt ((2:ℝ)^(l+r)))]

theorem combine (g : F) (hg : g.Monic) (a l : ℕ) [Fintype (AdjoinRoot g)ˣ]
    (hl : 1 ≤ l) (hr : g.natDegree+a ≤ l)
    (f : F → ℂ) (hf : ∀ p, ‖f p‖ ≤ 1)
    (b : H g a → ℂ) (hb : ∀ h, ‖b h‖ ≤ 1)
    (hfb : ∀ p : GoodPolynomial K g, b (mixedRayAt K a g p) = f p.val)
    (hm : ∀ χ : H g a →* ℂˣ, χ ≠ 1 →
      ‖mixedLambdaAt K g a l χ‖ ≤ ((g.natDegree+a-1:ℕ):ℝ) * Real.sqrt ((2:ℝ)^l)) :
    let M := (∑ h, b h) / (Fintype.card (H g a) : ℂ)
    ‖(∑ v : Fin l → K, if Irreducible (mon l v) then (l:ℂ)*f (mon l v) else 0) -
      (2:ℂ)^l * M‖ ≤ 5 * (l:ℝ) * Real.sqrt (2^(l+(g.natDegree+a))) := by
  intro M
  let E := ((g.natDegree+a-1:ℕ):ℝ) * Real.sqrt ((2:ℝ)^l)
  have he : 0 ≤ E := by unfold E; positivity
  have u := weighted (goodDegree K g l) (mixedRayAt K a g)
    (fun p => (polyMangoldt K p.val:ℂ)) b hb E he hm
  simp only [hfb] at u
  rw [sum_good_degree K g l (fun p => (polyMangoldt K p:ℂ)*f p),
    sum_good_degree K g l (fun p => (polyMangoldt K p:ℂ))] at u
  have z := reanchor_nonunits K g hg.ne_zero l hl f hf M (avgNorm b hb)
  rw [ZMod.card, Nat.cast_ofNat] at z
  rw [sumMon l (fun p => if Irreducible p then (l:ℂ)*f p else 0)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (proper l hl f hf) z).trans ?_)
  refine le_trans ?_ (pay l (g.natDegree+a) g.natDegree hl hr (by omega))
  refine add_le_add le_rfl (add_le_add (u.trans ?_) le_rfl)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sizes g hg a)) he

open FqMonicThree.TrueL FqMonicThree.RayApprox
theorem vanish (g : F) (hg : g.Monic) (a : ℕ) (χ : H g a →* ℂˣ) (hχ : χ ≠ 1) :
    ∑ p ∈ goodDegree K g (g.natDegree+a), (χ (mixedRayAt K a g p) : ℂ) = 0 := by
  let r := g.natDegree+a
  let W := rayWeight K g a χ
  calc
    _ = ∑ p ∈ goodDegree K g r, W p.val := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [W, rayWeight, p.property,and_self, ↓reduceDIte]
    _ = ∑ p ∈ (monicDegreePolys K r).filter (fun p => IsCoprime p g), W p :=
      sum_good_degree K g r W
    _ = rayCoeff K g a χ r := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hn
      have h : ¬ IsCoprime p g := fun hc => hn (Finset.mem_filter.mpr ⟨hp,hc⟩)
      simp [W,rayWeight,h]
    _ = 0 := rayCoeff_large_zero K g a hg χ hχ r le_rfl

end
end Test17

open Test17 FqMonicThree.RayApprox

private theorem ff17Root : HasMixedRootBound (ZMod 2) := by
  let : IsAlgClosed (primeRowAmbient 2) := IsAlgClosure.isAlgClosed (ZMod 2)
  exact FqMonicThree.Twist.hasMixedRootBound_of_fixed_plane_rows
    (K:=ZMod 2) (Ω:=primeRowAmbient 2) 2 (GoldbachDesk.Hayes.actualPrimeProjectedRows 2)

theorem Conjectures.Goldbach.Ff17HayesTest : (by
  classical
  exact
    let F := Polynomial (ZMod 2)
    let mon := fun (k : ℕ) (v : Fin k → ZMod 2) =>
      (Polynomial.X : F)^k + ∑ i : Fin k, Polynomial.C (v i) * Polynomial.X^(i.val)
    let top := fun (f : F) (i : ℕ) => if i ≤ f.natDegree then f.coeff (f.natDegree-i) else 0
    ∃ C : ℝ, 0 < C ∧ ∀ (g : F), g ≠ 0 → ∀ a l : ℕ,
      let r := g.natDegree + a
      1 ≤ l → r ≤ l → ∀ f : F → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      (∀ x, ¬ IsCoprime x g → f x = 0) →
      (∀ x y : F, x ≠ 0 → y ≠ 0 → g ∣ x-y → (∀ i, 1 ≤ i → i ≤ a → top x i = top y i) → f x = f y) →
      let U := Finset.univ.filter (fun v : Fin r → ZMod 2 => IsCoprime (mon r v) g)
      let avg := (∑ v ∈ U, f (mon r v)) / (U.card : ℂ)
      ‖(∑ v : Fin l → ZMod 2, if Irreducible (mon l v) then (l : ℂ) * f (mon l v) else 0) -
        (2 : ℂ)^l * avg‖ ≤ C * (l : ℝ) * Real.sqrt ((2 : ℝ)^(l+r))) := by
  classical
  refine ⟨5,by norm_num,?_⟩
  intro g hg a l r hl hr f hf _ he
  have mg := monic2 g hg
  let := residueUnitsFintype g mg
  obtain ⟨b,hb,hfb⟩ := Test17.factor g a f hf he
  have hm := ff17Root g mg a l hl
  rw [ZMod.card, Nat.cast_ofNat] at hm
  have hy := combine g mg a l hl hr f hf b hb hfb hm
  dsimp only at hy
  rw [←average g mg a f b hb hfb (vanish g mg a)] at hy
  exact hy
