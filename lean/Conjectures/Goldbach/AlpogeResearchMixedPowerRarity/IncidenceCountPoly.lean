import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.IncidenceCountDefs

/- IncidenceCountPoly -/
section

/-! Ordinary fibers of an incidence polynomial and its exceptional coefficient locus. -/

noncomputable section
namespace MixPow.Incidence
open Finset MvPolynomial

private theorem denominator {n : ℕ} {a b : Slot → ℕ} (h : Rep n a b) :
    n.Coprime (b 0 ^ 3) := by
  have hco : (b 0).Coprime n := by
    rw [← h.eqn 0, pow_succ (b 0) 2, Nat.coprime_add_mul_right_right]
    exact ((h.cop 0).pow_left _).symm
  exact (hco.pow_left _).symm

private theorem rho_eq {X : ℕ} {x y : Index → ℚ} (hx : Valid X x) (hy : Valid X y)
    (h : rho x = rho y) : x none = y none := by
  obtain ⟨n, a, b, hn, _, hr, rfl⟩ := hx
  obtain ⟨m, c, d, hm, _, hs, rfl⟩ := hy
  change (b 0 : ℚ) ^ 3 / n = (d 0 : ℚ) ^ 3 / m at h
  have hc : b 0 ^ 3 * m = d 0 ^ 3 * n := by
    exact_mod_cast (div_eq_div_iff (by positivity : (n : ℚ) ≠ 0)
      (by positivity : (m : ℚ) ≠ 0)).mp h
  have hnm : n ∣ m := (denominator hr).dvd_of_dvd_mul_left (by rw [hc]; exact dvd_mul_left _ _)
  have hmn : m ∣ n := (denominator hs).dvd_of_dvd_mul_left (by rw [← hc]; exact dvd_mul_left _ _)
  change (n : ℚ) = m
  exact_mod_cast Nat.dvd_antisymm hnm hmn

theorem ordinary {D : ℕ} {P : MvPolynomial (Option Slot) ℚ}
    (hp : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ Q : MvPolynomial Slot ℚ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
      ∀ w : Slot → ℚ, eval w Q ≠ 0 →
      ∀ (X : ℕ) (T : Finset (Index → ℚ)), Set.InjOn (fun x : Index → ℚ => x none) T →
        (∀ x ∈ T, Valid X x ∧ eval (ins (rho x) w) P = 0) → T.card ≤ D := by
  let F := optionEquivLeft ℚ Slot P
  have hF : F ≠ 0 := (map_ne_zero_iff (optionEquivLeft ℚ Slot)
    (optionEquivLeft ℚ Slot).injective).mpr hp
  refine ⟨F.coeff F.natDegree, ?_, (totalDegree_coeff_optionEquivLeft_le ℚ Slot P _).trans hd, ?_⟩
  · rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hF
  intro w hw X T hinj hT
  let f := Polynomial.map (eval w) F
  have hf : f ≠ 0 := by
    intro hzero
    apply hw
    rw [← Polynomial.coeff_map, show Polynomial.map (eval w) F = 0 from hzero,
      Polynomial.coeff_zero]
  have hdeg : f.natDegree ≤ D := by
    refine Polynomial.natDegree_map_le.trans ?_
    unfold F
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans hd
  have hinj' : Set.InjOn (rho (K := ℚ)) T := by
    intro x hx y hy hxy
    exact hinj hx hy (rho_eq (hT x hx).1 (hT y hy).1 hxy)
  have hroot : Set.MapsTo (rho (K := ℚ)) T f.roots.toFinset := by
    intro x hx
    rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    exact (optionEquivLeft_elim_eval ℚ Slot w (rho x) P).symm.trans (hT x hx).2
  exact (card_le_card_of_injOn rho hroot hinj').trans
    ((Multiset.toFinset_card_le f.roots).trans ((Polynomial.card_roots' f).trans hdeg))

open scoped NNRat

private theorem zeros {Q : MvPolynomial Slot ℚ} (hQ : Q ≠ 0)
    {S : Finset ℚ} (hS : S.Nonempty) :
    ((Fintype.piFinset fun _ : Slot => S).filter (fun f => eval f Q = 0)).card ≤
      Q.totalDegree * S.card ^ 2 := by
  have hsp : (0 : ℚ≥0) < S.card := by exact_mod_cast card_pos.mpr hS
  have h := (div_le_iff₀ (by positivity : (0 : ℚ≥0) < (S.card : ℚ≥0)^3)).mp
    (schwartz_zippel_totalDegree hQ S)
  rw [show (Q.totalDegree : ℚ≥0) / S.card * (S.card : ℚ≥0)^3 =
      Q.totalDegree * (S.card : ℚ≥0)^2 by
    rw [pow_succ _ 2, mul_comm ((S.card : ℚ≥0)^2), ← mul_assoc, div_mul_cancel₀ _ hsp.ne']] at h
  exact_mod_cast h

def rational (z : Slot → ℤ) : Slot → ℚ := fun i => z i

theorem grid {V : Finset (Slot → ℤ)} {H : ℕ} (hV : ∀ w ∈ V, ∀ i, |w i| ≤ (H : ℤ))
    {Q : MvPolynomial Slot ℚ} (hQ : Q ≠ 0) :
    V.card ≤ (2 * (H + 1)) ^ 3 ∧
      (V.filter (fun w => eval (rational w) Q = 0)).card ≤ Q.totalDegree * (2 * (H + 1)) ^ 2 := by
  let S := (Icc (-(H : ℤ)) H).image (fun z : ℤ => (z : ℚ))
  have hS : S.Nonempty := ⟨0, mem_image.mpr ⟨0, mem_Icc.mpr (by omega), by simp⟩⟩
  have hs : S.card ≤ 2 * (H + 1) := by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  have hinj : Function.Injective rational := by
    intro x y h
    funext i
    exact_mod_cast (show (x i : ℚ) = (y i : ℚ) from congrFun h i)
  have hmap : Set.MapsTo rational V (Fintype.piFinset fun _ : Slot => S) := by
    intro w hw
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_image.mpr ⟨w i, mem_Icc.mpr (abs_le.mp (hV w hw i)), rfl⟩
  constructor
  · refine (card_le_card_of_injOn rational hmap hinj.injOn).trans ?_
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left hs _
  · refine le_trans (card_le_card_of_injOn rational ?_ hinj.injOn)
      ((zeros hQ hS).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)))
    intro w hw
    obtain ⟨hwV, hwQ⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hmap hwV, hwQ⟩

end MixPow.Incidence

end

end
