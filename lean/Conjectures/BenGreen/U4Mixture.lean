import Mathlib
import Conjectures.BenGreen.U4Mixture.BoxNorm
import Conjectures.BenGreen.U4Mixture.AffineFit

/-!
# Proof of `Conjectures.BenGreen.U4Mixture`

Combines:
1. `BoxNorm.u_pow_le_gamma_rpow`: `δ ^ (2 ^ (s + 1)) ≤ (gammaEnergy μ) ^ κ`.
2. `AffineFit.mixture_rank_fit`: extracts an affine matrix map `x ↦ B0 + L0 x` with
   `E_x ∑_T μ(x, T) * p^(-rk(T - (B0 + L0 x))) ≥ (1/2) * c_q^2 * p^(-(4*A + 8) * Dstar R_γ)`.
3. Multilinear kernel lower bound (`ℙ_z[Ψ z ∈ ker A] ≥ p^(-rk A)`) and degree-`≤ s`
   `MvPolynomial` construction for `(x, y, z) ↦ ⟨(B0 + L0 x) Ψ(z), y⟩` pulled back by `L`.
-/

namespace Conjectures.BenGreen.U4Mixture.Assembly

noncomputable section

open scoped BigOperators
open Finset Classical
open Conjectures.BenGreen.U4Transfer.MatrixExact
open Conjectures.BenGreen.U4Mixture.BoxNorm
open Conjectures.BenGreen.U4Mixture.AffineFit

/-! ## Section 1: Multilinear Preimage Lower Bound -/

/-- For any multilinear map `Ψ` with `m ≥ 1` slots and any matrix `A : Fin j → Fin k → ZMod p`,
    the fraction of inputs `z` landing in `ker (Matrix.toLin' A)` is at least `p ^ (-matRank A)`. -/
lemma multilinear_preimage_ker_ge {p m j k : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (d : Fin m → ℕ)
    (Ψ : MultilinearMap (RingHom.id (ZMod p)) (fun b => Fin (d b) → ZMod p) (Fin k → ZMod p))
    (A : Fin j → Fin k → ZMod p) :
    let Z := (b : Fin m) → (Fin (d b) → ZMod p)
    (Fintype.card Z : ℝ) * (p : ℝ) ^ (-((matRank A : ℕ) : ℝ)) ≤
      ((Finset.univ.filter (fun z : Z => Ψ z ∈ LinearMap.ker (Matrix.toLin' A))).card : ℝ) := by
  intro Z
  let b₀ : Fin m := ⟨0, by omega⟩
  let Rest := (b : {b : Fin m // b ≠ b₀}) → (Fin (d b.1) → ZMod p)
  let U₀ := Fin (d b₀) → ZMod p
  let eZ : (U₀ × Rest) ≃ Z :=
    { toFun := fun ⟨u, r⟩ b => if h : b = b₀ then h ▸ u else r ⟨b, h⟩
      invFun := fun z => (z b₀, fun b => z b.1)
      left_inv := fun ⟨u, r⟩ => by
        ext
        · simp
        · rename_i b a; simp [b.2]
      right_inv := fun z => by
        ext b a
        by_cases h : b = b₀
        · subst h; simp
        · simp [h] }
  have hcard_Z : Fintype.card Z = Fintype.card U₀ * Fintype.card Rest := by
    rw [← Fintype.card_congr eZ, Fintype.card_prod]
  -- Count via fibers over `r : Rest`
  have hcard_fib :
      (Finset.univ.filter (fun z : Z => Ψ z ∈ LinearMap.ker (Matrix.toLin' A))).card =
      ∑ r : Rest, (Finset.univ.filter (fun u : U₀ =>
        Ψ (eZ (u, r)) ∈ LinearMap.ker (Matrix.toLin' A))).card := by
    rw [Finset.card_filter, ← Equiv.sum_comp eZ, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
  -- For each fixed `r : Rest`, `u ↦ Matrix.toLin' A (Ψ (eZ (u, r)))` is linear with range ⊆ range A
  have hfib_ge : ∀ r : Rest,
      (Fintype.card U₀ : ℝ) * (p : ℝ) ^ (-((matRank A : ℕ) : ℝ)) ≤
      ((Finset.univ.filter (fun u : U₀ =>
        Ψ (eZ (u, r)) ∈ LinearMap.ker (Matrix.toLin' A))).card : ℝ) := by
    intro r
    let z₀ : Z := eZ (0, r)
    have heZ_upd : ∀ u : U₀, eZ (u, r) = Function.update z₀ b₀ u := by
      intro u; ext b a
      by_cases h : b = b₀
      · subst h; simp [eZ, z₀]
      · simp [eZ, z₀, h]
    let Φ_r : U₀ →ₗ[ZMod p] (Fin j → ZMod p) :=
      (Matrix.toLin' A).comp (Ψ.toLinearMap z₀ b₀)
    have hmem_ker : ∀ u : U₀,
        Ψ (eZ (u, r)) ∈ LinearMap.ker (Matrix.toLin' A) ↔ u ∈ LinearMap.ker Φ_r := by
      intro u
      simp [Φ_r, LinearMap.mem_ker, heZ_upd, MultilinearMap.toLinearMap_apply]
    have hrange_le : LinearMap.range Φ_r ≤ LinearMap.range (Matrix.toLin' A) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨Ψ.toLinearMap z₀ b₀ u, rfl⟩
    have hrk_le : Module.finrank (ZMod p) (LinearMap.range Φ_r) ≤ matRank A :=
      Submodule.finrank_mono hrange_le
    have htot := LinearMap.finrank_range_add_finrank_ker Φ_r
    rw [Module.finrank_fin_fun] at htot
    have hdim_ge : d b₀ ≤ matRank A + Module.finrank (ZMod p) (LinearMap.ker Φ_r) := by omega
    have hcard_ker : (Finset.univ.filter (fun u : U₀ =>
        Ψ (eZ (u, r)) ∈ LinearMap.ker (Matrix.toLin' A))).card =
        p ^ Module.finrank (ZMod p) (LinearMap.ker Φ_r) := by
      have hfilt : (Finset.univ.filter (fun u : U₀ =>
          Ψ (eZ (u, r)) ∈ LinearMap.ker (Matrix.toLin' A))).card =
          Fintype.card (LinearMap.ker Φ_r) := by
        simp_rw [hmem_ker]
        exact (Fintype.card_subtype _).symm
      rw [hfilt, Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker Φ_r), ZMod.card]
    have hcard_U₀ : Fintype.card U₀ = p ^ d b₀ := by simp [U₀, ZMod.card]
    rw [hcard_ker, hcard_U₀]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpow_le : (p : ℝ) ^ d b₀ ≤ (p : ℝ) ^ (matRank A + Module.finrank (ZMod p) (LinearMap.ker Φ_r)) := by
      exact_mod_cast Nat.pow_le_pow_right (Fact.out : p.Prime).pos hdim_ge
    rw [Nat.cast_pow, Nat.cast_pow, Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ matRank A := pow_pos hp_pos _
    rw [← div_eq_mul_inv, div_le_iff₀ hpm_pos, ← pow_add, add_comm]
    exact hpow_le
  rw [hcard_Z, Nat.cast_mul, hcard_fib, Nat.cast_sum]
  calc ((Fintype.card U₀ : ℝ) * (Fintype.card Rest : ℝ)) * (p : ℝ) ^ (-((matRank A : ℕ) : ℝ))
      = ∑ _r : Rest, ((Fintype.card U₀ : ℝ) * (p : ℝ) ^ (-((matRank A : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ∑ r : Rest, ((Finset.univ.filter (fun u : U₀ =>
          Ψ (eZ (u, r)) ∈ LinearMap.ker (Matrix.toLin' A))).card : ℝ) :=
          Finset.sum_le_sum fun r _ => hfib_ge r

/-! ## Section 2: Degree-`≤ s` `MvPolynomial` Construction -/

/-- Degree-`≤ 1` `MvPolynomial` representing any linear functional `ℓ : (Fin n → ZMod p) →ₗ ZMod p`. -/
def linPoly {p n : ℕ} (ℓ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ r : Fin n, MvPolynomial.C (ℓ (Pi.single r 1)) * MvPolynomial.X r

lemma eval_linPoly {p n : ℕ} (ℓ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (v : Fin n → ZMod p) :
    MvPolynomial.eval v (linPoly ℓ) = ℓ v := by
  unfold linPoly
  rw [map_sum]
  have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : ZMod p) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul, mul_comm]

private lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.totalDegree_zero]
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_prod_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.totalDegree_one]
  | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

lemma totalDegree_linPoly_le {p n : ℕ} [Fact p.Prime]
    (ℓ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (linPoly ℓ).totalDegree ≤ 1 := by
  unfold linPoly
  refine totalDegree_sum_le Finset.univ _ 1 fun r _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- Expansion of a multilinear map on `m` coordinate spaces in the standard basis. -/
lemma multilinear_basis_expand {p m : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (d : Fin m → ℕ)
    (Ψ : MultilinearMap (RingHom.id (ZMod p)) (fun b => Fin (d b) → ZMod p) W)
    (z : (b : Fin m) → (Fin (d b) → ZMod p)) :
    Ψ z = ∑ τ : (b : Fin m) → Fin (d b),
      (∏ b : Fin m, z b (τ b)) • Ψ (fun b => Pi.single (τ b) 1) := by
  -- Induct on `l : List (Fin m)` of coordinates to expand
  have haux : ∀ (l : List (Fin m)), l.Nodup →
      ∀ (w : (b : Fin m) → (Fin (d b) → ZMod p)),
      Ψ w = ∑ τ : (b : {b : Fin m // b ∈ l}) → Fin (d b.1),
        (∏ b : {b : Fin m // b ∈ l}, w b.1 (τ b)) •
          Ψ (fun c => if hc : c ∈ l then Pi.single (τ ⟨c, hc⟩) 1 else w c) := by
    intro l hl
    induction l with
    | nil =>
        intro w
        have huniq : (Finset.univ : Finset ((b : {b : Fin m // b ∈ ([] : List (Fin m))}) → Fin (d b.1))) =
            {fun b => nomatch b.2} := by
          ext τ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext ⟨_, hb⟩; exact nomatch hb
        rw [huniq, Finset.sum_singleton]
        have hprod : ∏ b : {b : Fin m // b ∈ ([] : List (Fin m))}, w b.1 ((fun b => nomatch b.2) b) = 1 :=
          Finset.prod_eq_one fun b _ => nomatch b.2
        rw [hprod, one_smul]
        congr 1
    | cons b rest ih =>
        intro w
        have hb_not : b ∉ rest := (List.nodup_cons.mp hl).1
        have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hl).2
        have hw_b : w b = ∑ t : Fin (d b), w b t • Pi.single t (1 : ZMod p) := by
          ext a; simp [Finset.sum_apply, Pi.single_apply]
        have h1 : Ψ w = ∑ t : Fin (d b), w b t • Ψ (Function.update w b (Pi.single t 1)) := by
          have hupd : Ψ w = Ψ.toLinearMap w b (w b) := by simp [MultilinearMap.toLinearMap_apply]
          conv_lhs => rw [hupd, hw_b, map_sum]
          refine Finset.sum_congr rfl fun t _ => by
            rw [map_smul, MultilinearMap.toLinearMap_apply]
        rw [h1]
        have hstep : ∀ t : Fin (d b),
            Ψ (Function.update w b (Pi.single t 1)) =
            ∑ τ' : (c : {c : Fin m // c ∈ rest}) → Fin (d c.1),
              (∏ c : {c : Fin m // c ∈ rest}, w c.1 (τ' c)) •
                Ψ (fun c => if hc : c ∈ rest then Pi.single (τ' ⟨c, hc⟩) 1
                  else Function.update w b (Pi.single t 1) c) := by
          intro t
          rw [ih hrest_nodup (Function.update w b (Pi.single t 1))]
          refine Finset.sum_congr rfl fun τ' _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun ⟨c, hc⟩ _ => ?_
          have hne : c ≠ b := fun h => hb_not (h ▸ hc)
          simp [hne]
        simp_rw [hstep, Finset.smul_sum, smul_smul]
        let eτ : (Fin (d b) × ((c : {c : Fin m // c ∈ rest}) → Fin (d c.1))) ≃
            ((c : {c : Fin m // c ∈ b :: rest}) → Fin (d c.1)) :=
          { toFun := fun ⟨t, τ'⟩ ⟨c, hc⟩ =>
              if hcb : c = b then hcb ▸ t
              else τ' ⟨c, (List.mem_cons.mp hc).resolve_left hcb⟩
            invFun := fun τ =>
              (τ ⟨b, List.mem_cons_self⟩, fun ⟨c, hc⟩ => τ ⟨c, List.mem_cons_of_mem _ hc⟩)
            left_inv := fun ⟨t, τ'⟩ => by
              ext
              · simp
              · rename_i c
                have hne : c.1 ≠ b := fun h => hb_not (h ▸ c.2)
                simp [hne]
            right_inv := fun τ => by
              ext ⟨c, hc⟩
              by_cases hcb : c = b
              · subst hcb; simp
              · simp [hcb] }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eτ]
        refine Finset.sum_congr rfl fun ⟨t, τ'⟩ _ => ?_
        have hprod : w b t * ∏ c : {c : Fin m // c ∈ rest}, w c.1 (τ' c) =
            ∏ c : {c : Fin m // c ∈ b :: rest}, w c.1 (eτ (t, τ') c) := by
          let b_sub : {c : Fin m // c ∈ b :: rest} := ⟨b, List.mem_cons_self⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b_sub)]
          congr 1
          · simp [b_sub, eτ]
          · refine Finset.prod_bij (fun c _ => ⟨c.1, List.mem_cons_of_mem _ c.2⟩)
              (fun c _ => Finset.mem_erase.mpr ⟨fun h => hb_not (by
                have : c.1 = b := congrArg Subtype.val h; exact this ▸ c.2), Finset.mem_univ _⟩)
              (fun c₁ _ c₂ _ h => Subtype.ext (by injection h))
              (fun c hc => by
                have hne : c.1 ≠ b := fun h => (Finset.mem_erase.mp hc).1 (Subtype.ext h)
                exact ⟨⟨c.1, (List.mem_cons.mp c.2).resolve_left hne⟩, Finset.mem_univ _, rfl⟩)
              (fun c _ => by
                have hne : c.1 ≠ b := fun h => hb_not (h ▸ c.2)
                simp [eτ, hne])
        rw [hprod]
        congr 2
        ext c a
        by_cases hcb : c = b
        · subst hcb; simp [hb_not, eτ]
        · by_cases hcr : c ∈ rest
          · simp [hcb, hcr, eτ]
          · have hnot : c ∉ b :: rest := by simp [hcb, hcr]
            simp [hcb, hcr, hnot]
  have hfull := haux (List.finRange m) (List.nodup_finRange m) z
  let eFin : ((b : Fin m) → Fin (d b)) ≃
      ((b : {b : Fin m // b ∈ List.finRange m}) → Fin (d b.1)) :=
    { toFun := fun τ b => τ b.1
      invFun := fun τ b => τ ⟨b, List.mem_finRange b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hfull, ← Equiv.sum_comp eFin]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod : ∏ b : Fin m, z b (τ b) =
      ∏ b : {b : Fin m // b ∈ List.finRange m}, z b.1 (eFin τ b) := by
    let eIdx : Fin m ≃ {b : Fin m // b ∈ List.finRange m} :=
      { toFun := fun b => ⟨b, List.mem_finRange b⟩
        invFun := fun b => b.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Equiv.prod_comp eIdx (fun b => z b.1 (eFin τ b))
  rw [hprod]
  congr 2
  ext b a
  simp [List.mem_finRange, eFin]

/-- Construction of the degree-`≤ s` `MvPolynomial` evaluating `(x, y, z) ↦ ⟨(B0 + L0 x) Ψ(z), y⟩`
    pulled back across `L : (Fin n → ZMod p) ≃ₗ X × Y × Z`. -/
lemma exists_phase_poly {s p i j k n : ℕ} [Fact p.Prime] (hs : 3 ≤ s)
    (d : Fin (s - 2) → ℕ)
    (Ψ : MultilinearMap (RingHom.id (ZMod p)) (fun b => Fin (d b) → ZMod p) (Fin k → ZMod p))
    (L : (Fin n → ZMod p) ≃ₗ[ZMod p]
      ((Fin i → ZMod p) × (Fin j → ZMod p) × ((b : Fin (s - 2)) → Fin (d b) → ZMod p)))
    (B0 : Fin j → Fin k → ZMod p)
    (L0 : (Fin i → ZMod p) →ₗ[ZMod p] (Fin j → Fin k → ZMod p)) :
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧
      ∀ v : Fin n → ZMod p,
        MvPolynomial.eval v ψ =
          ∑ a : Fin j, (∑ b : Fin k, (B0 + L0 (L v).1) a b * Ψ (L v).2.2 b) * (L v).2.1 a := by
  let projX : (Fin n → ZMod p) →ₗ[ZMod p] (Fin i → ZMod p) :=
    (LinearMap.fst (ZMod p) _ _).comp L.toLinearMap
  let projY : (Fin n → ZMod p) →ₗ[ZMod p] (Fin j → ZMod p) :=
    (LinearMap.fst (ZMod p) _ _).comp ((LinearMap.snd (ZMod p) _ _).comp L.toLinearMap)
  let projZ : (Fin n → ZMod p) →ₗ[ZMod p] ((b : Fin (s - 2)) → Fin (d b) → ZMod p) :=
    (LinearMap.snd (ZMod p) _ _).comp ((LinearMap.snd (ZMod p) _ _).comp L.toLinearMap)
  let P : Fin j → Fin k → MvPolynomial (Fin n) (ZMod p) := fun a b =>
    MvPolynomial.C (B0 a b) +
      linPoly (((LinearMap.proj b).comp ((LinearMap.proj a).comp L0)).comp projX)
  let Q : Fin j → MvPolynomial (Fin n) (ZMod p) := fun a =>
    linPoly ((LinearMap.proj a).comp projY)
  let R : (c : Fin (s - 2)) → Fin (d c) → MvPolynomial (Fin n) (ZMod p) := fun c t =>
    linPoly ((LinearMap.proj t).comp ((LinearMap.proj c).comp projZ))
  let S : Fin k → MvPolynomial (Fin n) (ZMod p) := fun b =>
    ∑ τ : (c : Fin (s - 2)) → Fin (d c),
      MvPolynomial.C (Ψ (fun c => Pi.single (τ c) 1) b) * ∏ c : Fin (s - 2), R c (τ c)
  let ψ : MvPolynomial (Fin n) (ZMod p) :=
    ∑ a : Fin j, (∑ b : Fin k, P a b * S b) * Q a
  have hdegP : ∀ a b, (P a b).totalDegree ≤ 1 := fun a b =>
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp [MvPolynomial.totalDegree_C]) (totalDegree_linPoly_le _))
  have hdegQ : ∀ a, (Q a).totalDegree ≤ 1 := fun a => totalDegree_linPoly_le _
  have hdegR : ∀ c t, (R c t).totalDegree ≤ 1 := fun c t => totalDegree_linPoly_le _
  have hdegS : ∀ b, (S b).totalDegree ≤ s - 2 := by
    intro b
    refine totalDegree_sum_le Finset.univ _ (s - 2) fun τ _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_prod_le Finset.univ _).trans ?_
    calc ∑ c : Fin (s - 2), (R c (τ c)).totalDegree
        ≤ ∑ _c : Fin (s - 2), 1 := Finset.sum_le_sum fun c _ => hdegR c (τ c)
      _ = s - 2 := by simp
  have hdegψ : ψ.totalDegree ≤ s := by
    refine totalDegree_sum_le Finset.univ _ s fun a _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsum : (∑ b : Fin k, P a b * S b).totalDegree ≤ 1 + (s - 2) := by
      refine totalDegree_sum_le Finset.univ _ (1 + (s - 2)) fun b _ => ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hdegP a b) (hdegS b))
    have hq := hdegQ a
    omega
  refine ⟨ψ, hdegψ, ?_⟩
  intro v
  have hevalP : ∀ a b, MvPolynomial.eval v (P a b) = (B0 + L0 (L v).1) a b := by
    intro a b
    simp [P, eval_linPoly, projX]
  have hevalQ : ∀ a, MvPolynomial.eval v (Q a) = (L v).2.1 a := by
    intro a; simp [Q, eval_linPoly, projY]
  have hevalS : ∀ b, MvPolynomial.eval v (S b) = Ψ (L v).2.2 b := by
    intro b
    simp only [S, map_sum, map_mul, MvPolynomial.eval_C, map_prod, R, eval_linPoly, projZ,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
    have hexp := congrFun (multilinear_basis_expand d Ψ (L v).2.2) b
    rw [hexp, Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [ψ, map_sum, map_mul, hevalP, hevalQ, hevalS]

set_option maxRecDepth 4096 in
/-- Abstract positive coefficient `C_D = 10^5 * C1^170` with `Dstar R = C_D * R`. -/
lemma exists_Dstar_coeff : ∃ C_D : ℝ, 0 < C_D ∧ ∀ R : ℝ, Dstar R = C_D * R :=
  ⟨(10 : ℝ) ^ 5 * C1 ^ (170 : ℕ),
    mul_pos (pow_pos (by norm_num) 5) (pow_pos C1_pos 170), fun _ => rfl⟩

end

end Conjectures.BenGreen.U4Mixture.Assembly

open scoped BigOperators
open Finset Classical
open Conjectures.BenGreen.U4Transfer.MatrixExact
open Conjectures.BenGreen.U4Mixture.BoxNorm
open Conjectures.BenGreen.U4Mixture.AffineFit
open Conjectures.BenGreen.U4Mixture.Assembly

theorem Conjectures.BenGreen.U4Mixture : (by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧
    ∀ (s p : ℕ) [Fact p.Prime], 3 ≤ s → s < p → ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ (i j k : ℕ) (d : Fin (s-2) → ℕ),
    let U := fun b => Fin (d b) → ZMod p
    let Y := Fin j → ZMod p
    let W := Fin k → ZMod p
    let X := Fin i → ZMod p
    let Z := (b : Fin (s-2)) → U b
    let M := Fin j → Fin k → ZMod p
    ∀ (Ψ : MultilinearMap (RingHom.id (ZMod p)) U W) (μ : X → M → ℝ),
    (∀ H : Submodule (ZMod p) W, ((Finset.univ.filter (fun z : Z => Ψ z ∈ H)).card : ℝ) ≤
      (Fintype.card Z : ℝ) * (p : ℝ)^(-(κ * ((k - Module.finrank (ZMod p) H : ℕ) : ℝ)))) →
    (∀ x T, 0 ≤ μ x T) → (∀ x, (∑ T, μ x T) ≤ 1) →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ L : V ≃ₗ[ZMod p] (X × Y × Z),
    let f := fun v : V => ∑ T : M, (μ (L v).1 T : ℂ) * ZMod.stdAddChar
      (∑ a, (∑ b, T a b * Ψ (L v).2.2 b) * (L v).2.1 a)
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (s+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(s+1) : ℕ) ≤ ((((p : ℂ)^(n))^(s+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (s+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧
    c * δ^(K * 2^(s+1) * Real.log p / κ) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  classical
  obtain ⟨K_q, hKq1, hQuad⟩ := exists_hQuad_log
  obtain ⟨C_D, hCD_pos, hDstar_eq⟩ := exists_Dstar_coeff
  set K : ℝ := 24 * K_q * C_D
  have hK_pos : 0 < K := mul_pos (mul_pos (by norm_num) (by linarith)) hCD_pos
  refine ⟨K, hK_pos, ?_⟩
  intro s p _ hs hsp κ hκ0 hκ1
  have hp5 : 5 ≤ p := by
    have hprime : p.Prime := Fact.out
    have hgt3 : 3 < p := lt_of_le_of_lt hs hsp
    have hne4 : p ≠ 4 := fun h => by rw [h] at hprime; exact absurd hprime (by decide)
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := one_le_log_of_five_le hp5
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le zero_lt_one hlogp_ge1
  set A : ℝ := K_q * Real.log (p : ℝ)
  set c_q : ℝ := (2 : ℝ) ^ (-A)
  have hA1 : 1 ≤ A := by
    have : 1 * 1 ≤ K_q * Real.log (p : ℝ) := mul_le_mul hKq1 hlogp_ge1 zero_le_one (by linarith)
    simpa [A] using this
  have hcq0 : 0 < c_q := Real.rpow_pos_of_pos (by norm_num) _
  have hcq1 : c_q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  set c_final : ℝ := (1 / 2) * c_q ^ 2 * (p : ℝ) ^ (-(48 * K_q * C_D * Real.log (p : ℝ)))
  have hc_final_pos : 0 < c_final :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hcq0)) (Real.rpow_pos_of_pos hp_pos _)
  refine ⟨c_final, hc_final_pos, ?_⟩
  intro i j k d U Y W X Z M Ψ μ hΨ hμ_nn hμ_sum n V _N L f δ hδ0 hδ1 D hU
  let _instX : Fintype X := inferInstanceAs (Fintype (Fin i → ZMod p))
  let _instY : Fintype Y := inferInstanceAs (Fintype (Fin j → ZMod p))
  let _instZ : Fintype Z := inferInstanceAs (Fintype ((b : Fin (s - 2)) → Fin (d b) → ZMod p))
  let _instM : Fintype M := inferInstanceAs (Fintype (Fin j → Fin k → ZMod p))
  -- Step 1: `δ ^ (2 ^ (s + 1)) ≤ (gammaEnergy μ) ^ κ`, hence `γ := δ ^ (2 ^ (s + 1) / κ) ≤ gammaEnergy μ`
  have hstep1 : δ ^ (2 ^ (s + 1) : ℕ) ≤ (gammaEnergy μ) ^ κ :=
    hU.trans (u_pow_le_gamma_rpow hs hκ0 hκ1 Ψ μ hΨ hμ_nn hμ_sum L)
  have hgamma_nn : 0 ≤ gammaEnergy μ := by
    unfold gammaEnergy
    refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) 3)) ?_
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hμ_nn _ _) (hμ_nn _ _)) (hμ_nn _ _)) (hμ_nn _ _))
          (Real.rpow_nonneg hp_pos.le _)
  set γ : ℝ := δ ^ (((2 : ℝ) ^ (s + 1 : ℕ)) / κ)
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hδ0 _
  have hγ1 : γ ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by positivity)
  have hγ_le : γ ≤ gammaEnergy μ := by
    have hpow := Real.rpow_le_rpow (pow_nonneg hδ0.le _) hstep1 (inv_nonneg.mpr hκ0.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le, ← Real.rpow_mul hgamma_nn,
        mul_inv_cancel₀ hκ0.ne', Real.rpow_one] at hpow
    simpa [γ, div_eq_mul_inv] using hpow
  -- Step 2 & 3: Affine matrix fit via `mixture_rank_fit`
  obtain ⟨B0, L0, hfit⟩ := mixture_rank_fit hp5 hA1 hcq0 hcq1 (hQuad p hp5) μ hμ_nn hμ_sum hγ0 hγ1 hγ_le
  -- Step 4: Construct the degree-`≤ s` polynomial `ψ` and lower-bound the correlation
  obtain ⟨ψ, hdegψ, hevalψ⟩ := exists_phase_poly hs d Ψ L B0 L0
  refine ⟨ψ, hdegψ, ?_⟩
  -- Compute `((p : ℂ) ^ n)⁻¹ * ∑ v : V, f v * ZMod.stdAddChar (-(MvPolynomial.eval v ψ))`
  have hcard_prod : (p : ℂ) ^ n = (Fintype.card X : ℂ) * (Fintype.card Y : ℂ) * (Fintype.card Z : ℂ) := by
    have hnat : p ^ n = Fintype.card X * Fintype.card Y * Fintype.card Z := by
      have hV : Fintype.card V = p ^ n := by simp [V, ZMod.card]
      rw [← hV, Fintype.card_congr L.toEquiv, Fintype.card_prod, Fintype.card_prod, mul_assoc]
    exact_mod_cast hnat
  have hcorr_eq : ((p : ℂ) ^ n)⁻¹ * ∑ v : V, f v * ZMod.stdAddChar (-(MvPolynomial.eval v ψ)) =
      (((Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ T : M,
        μ x T * (((Finset.univ.filter (fun z : Z =>
          Ψ z ∈ LinearMap.ker (Matrix.toLin' (T - (B0 + L0 x))))).card : ℝ) /
          (Fintype.card Z : ℝ)) : ℝ) : ℂ) := by
    rw [← Equiv.sum_comp L.symm.toEquiv]
    simp only [LinearEquiv.coe_toEquiv]
    have hterm : ∀ xyz : X × Y × Z,
        f (L.symm xyz) * (ZMod.stdAddChar (-(MvPolynomial.eval (L.symm xyz) ψ)) : ℂ) =
        ∑ T : M, (μ xyz.1 T : ℂ) *
          (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, (T - (B0 + L0 xyz.1)) a b * Ψ xyz.2.2 b) * xyz.2.1 a) : ℂ) := by
      intro ⟨x, y, z⟩
      simp only [f, LinearEquiv.apply_symm_apply, hevalψ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      refine congrArg ((μ x T : ℂ) * ·) (congrArg (fun t => (ZMod.stdAddChar t : ℂ)) ?_)
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      change T a b * Ψ z b * y a - (B0 + L0 x) a b * Ψ z b * y a =
        (T a b - (B0 + L0 x) a b) * Ψ z b * y a
      ring
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X,
        ∑ yz : Y × Z, ∑ T : M, (μ x T : ℂ) *
          (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, (T - (B0 + L0 x)) a b * Ψ yz.2 b) * yz.1 a) : ℂ) =
        ∑ T : M, (μ x T : ℂ) *
          ((Fintype.card Y : ℂ) *
            ((Finset.univ.filter (fun z : Z =>
              Ψ z ∈ LinearMap.ker (Matrix.toLin' (T - (B0 + L0 x))))).card : ℂ)) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      congr 1
      have hsumY : ∀ z : Z,
          ∑ y : Y, (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, (T - (B0 + L0 x)) a b * Ψ z b) * y a) : ℂ) =
          (Fintype.card Y : ℂ) * (if Ψ z ∈ LinearMap.ker (Matrix.toLin' (T - (B0 + L0 x))) then 1 else 0) := by
        intro z
        set v : Fin j → ZMod p := fun a => ∑ b : Fin k, (T - (B0 + L0 x)) a b * Ψ z b
        have havg := avg_stdAddChar_dot (p := p) v
        have hcardY_ne : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Y)).ne'
        have hmul := congrArg ((Fintype.card Y : ℂ) * ·) havg
        rw [mul_inv_cancel_left₀ hcardY_ne] at hmul
        have hiff : v = 0 ↔ Ψ z ∈ LinearMap.ker (Matrix.toLin' (T - (B0 + L0 x))) := by
          rw [LinearMap.mem_ker]
          have hlin_eq : ∀ a : Fin j,
              (Matrix.toLin' (T - (B0 + L0 x))) (Ψ z) a = v a := fun _ => rfl
          constructor
          · intro hv; ext a; rw [hlin_eq]; exact congrFun hv a
          · intro hk; ext a; rw [← hlin_eq]; exact congrFun hk a
        simpa [hiff] using hmul
      simp_rw [hsumY]
      rw [← Finset.mul_sum, Finset.sum_boole]
    simp_rw [hinner]
    rw [hcard_prod]
    have hcardX : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := X)).ne'
    have hcardY : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Y)).ne'
    have hcardZ : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Z)).ne'
    push_cast
    simp_rw [div_eq_mul_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T _ => ?_
    field_simp [hcardX, hcardY, hcardZ]
  rw [hcorr_eq]
  have hcorr_nn : 0 ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ T : M,
      μ x T * (((Finset.univ.filter (fun z : Z =>
        Ψ z ∈ LinearMap.ker (Matrix.toLin' (T - (B0 + L0 x))))).card : ℝ) / (Fintype.card Z : ℝ)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun T _ =>
        mul_nonneg (hμ_nn x T) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  rw [Complex.norm_real, Real.norm_of_nonneg hcorr_nn]
  -- Lower bound each kernel fraction by `p^(-matRank ...)` using `multilinear_preimage_ker_ge`
  have hker_lb : (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ T : M,
        μ x T * (p : ℝ) ^ (-((matRank (T - (B0 + L0 x)) : ℕ) : ℝ)) ≤
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ T : M,
        μ x T * (((Finset.univ.filter (fun z : Z =>
          Ψ z ∈ LinearMap.ker (Matrix.toLin' (T - (B0 + L0 x))))).card : ℝ) / (Fintype.card Z : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun T _ => ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ (hμ_nn x T)
    have hcardZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hcardZ_pos, mul_comm]
    exact multilinear_preimage_ker_ge (by omega : 1 ≤ s - 2) d Ψ (T - (B0 + L0 x))
  refine le_trans ?_ (hfit.trans hker_lb)
  -- Final exponent algebra: `c_final * δ^(K * 2^(s+1) * log p / κ) ≤ (1/2) * c_q^2 * p^(-(4*A + 8) * Dstar R_γ)`
  set R_γ : ℝ := 4 + 2 * (Real.log (1 / γ) / Real.log (p : ℝ))
  have hexp_le : (4 * A + 8) * Dstar R_γ ≤
      48 * K_q * C_D * Real.log (p : ℝ) + 24 * K_q * C_D * Real.log (1 / γ) := by
    have h4A8 : 4 * A + 8 ≤ 12 * A := by linarith
    have hD_eq : Dstar R_γ = C_D * R_γ := hDstar_eq R_γ
    have hR_nn : 0 ≤ R_γ := by
      have : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ((one_le_div hγ0).mpr hγ1)
      have : 0 ≤ Real.log (1 / γ) / Real.log (p : ℝ) := div_nonneg this hlogp_pos.le
      dsimp [R_γ]; linarith
    have h1 : (4 * A + 8) * Dstar R_γ ≤ (12 * A) * (C_D * R_γ) := by
      rw [hD_eq]
      exact mul_le_mul_of_nonneg_right h4A8 (mul_nonneg hCD_pos.le hR_nn)
    refine h1.trans_eq ?_
    dsimp [A, R_γ]
    have hcancel : Real.log (p : ℝ) * (Real.log (1 / γ) / Real.log (p : ℝ)) = Real.log (1 / γ) :=
      mul_div_cancel₀ _ hlogp_pos.ne'
    calc 12 * (K_q * Real.log (p : ℝ)) * (C_D * (4 + 2 * (Real.log (1 / γ) / Real.log (p : ℝ))))
        = 48 * K_q * C_D * Real.log (p : ℝ) +
          24 * K_q * C_D * (Real.log (p : ℝ) * (Real.log (1 / γ) / Real.log (p : ℝ))) := by ring
      _ = 48 * K_q * C_D * Real.log (p : ℝ) + 24 * K_q * C_D * Real.log (1 / γ) := by rw [hcancel]
  have hpow_ge : (p : ℝ) ^ (-(48 * K_q * C_D * Real.log (p : ℝ))) *
      δ ^ (K * 2 ^ (s + 1) * Real.log (p : ℝ) / κ) ≤
      (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ) := by
    have hδ_eq : δ ^ (K * 2 ^ (s + 1) * Real.log (p : ℝ) / κ) =
        (p : ℝ) ^ (-(24 * K_q * C_D * Real.log (1 / γ))) := by
      have hγ_rpow : (p : ℝ) ^ (-(24 * K_q * C_D * Real.log (1 / γ))) =
          γ ^ (K * Real.log (p : ℝ)) := by
        rw [Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos hγ0]
        congr 1
        rw [one_div, Real.log_inv]
        dsimp [K]; ring
      rw [hγ_rpow]
      dsimp only [γ]
      rw [← Real.rpow_mul hδ0.le]
      congr 1; ring
    rw [hδ_eq, ← Real.rpow_add hp_pos]
    apply Real.rpow_le_rpow_of_exponent_le hp_gt1.le
    linarith
  dsimp only [c_final]
  have hfront_nn : 0 ≤ (1 / 2) * c_q ^ 2 := by positivity
  calc (1 / 2) * c_q ^ 2 * (p : ℝ) ^ (-(48 * K_q * C_D * Real.log (p : ℝ))) *
        δ ^ (K * 2 ^ (s + 1) * Real.log (p : ℝ) / κ)
      = ((1 / 2) * c_q ^ 2) * ((p : ℝ) ^ (-(48 * K_q * C_D * Real.log (p : ℝ))) *
          δ ^ (K * 2 ^ (s + 1) * Real.log (p : ℝ) / κ)) := by ring
    _ ≤ ((1 / 2) * c_q ^ 2) * (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ) :=
        mul_le_mul_of_nonneg_left hpow_ge hfront_nn
    _ = (1 / 2) * c_q ^ 2 * (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ) := by ring
