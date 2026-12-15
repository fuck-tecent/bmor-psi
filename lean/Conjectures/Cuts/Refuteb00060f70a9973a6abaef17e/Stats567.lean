import Conjectures.Cuts.Refuteb00060f70a9973a6abaef17e.Supply567

section
namespace PL567.Lift
open Finset RandomBlock Scale
open scoped Classical
noncomputable section

variable {S K V : Type} [Field K] [Fintype S] [Fintype K] [Fintype V] [Nonempty (S ≃ K)]
  {G : SimpleGraph S} {q D : ℕ} {U : Finset (S ↪ V)}

def draws (S K : Type) [Field K] [Fintype S] [Fintype K] [Nonempty (S ≃ K)]
    (q : ℕ) (he : 1 ≤ q) (U : Finset (S ↪ V)) : Law (U → Draw S K) :=
  Law.pi fun _ : U => random S K q he

lemma cell_fail (β : K) (size : Size q D) (he : 1 ≤ q) (hs : Fintype.card S = q)
    (hk : Fintype.card K = q) (g : Good q D U)
    (deg : ∀ z, (univ.filter (G.Adj z)).card ≤ 2*D)
    (z : V) (p : Fin 24 → Geo.Cell K) (P : Fin 24 → Finset (Geo.Dir K)) :
    (draws S K q he U).P (fun η =>
      (∀ i, (P i).card ≤ 2) ∧
      (2:ℝ)^32 * d q / (b q:ℝ) * activation q^(∑ i, (P i).card) <
        (cells β (fun i : U => i.val) G η z p P:ℝ)) ≤ Real.exp (-(q:ℝ)^4) := by
  by_cases hp : ∀ i, (P i).card ≤ 2
  · have sum : (∑ i, (P i).card) ≤ 48 := by
      apply le_trans (sum_le_sum fun i _ => hp i)
      simp
    have hd := prices size _ sum
    simp only [hp,implies_true,true_and]
    refine (P_total size hs g z (random S K q he) (fun s ω => countCells β G ω s p P)
        ?_ ?_ ?_ hd.1 hd.2)
    · have ha : 0 ≤ activation q := by unfold activation; positivity
      positivity
    · intro a x
      exact (card_filter_le ..).trans (card_univ.trans hs).le
    · intro a
      have hg : ((univ.filter (G.Adj a)).card:ℝ) ≤ 2*D := by exact_mod_cast deg a
      have ha : 0 ≤ activation q := by unfold activation; positivity
      exact (E_countCells q he β G a p P hk (by have := size.seed; omega)).trans
        (mul_le_mul_of_nonneg_right hg (by positivity))
  · simp only [hp,false_and,Law.P_false]
    exact (Real.exp_pos _).le

lemma line_fail (β : K) (size : Size q D) (he : 1 ≤ q) (hs : Fintype.card S = q)
    (g : Good q D U) (z : V) (l : Path K) :
    (draws S K q he U).P (fun η =>
      16 * Position.weight q D < (lines β (fun i : U => i.val) η z l:ℝ)) ≤
    Real.exp (-(q:ℝ)^4) := by
  obtain ⟨h₁,h₂⟩ := line_prices size
  have ha : 0 ≤ activation q := by unfold activation; positivity
  refine P_total size hs g z (random S K q he)
    (fun s ω => if lineOn β ω s l then 1 else 0) (by positivity) ?_ ?_ h₁ h₂
  · intro s ω
    split <;> omega
  · intro s
    have t := P_lineOn q he β s l
    simpa [Law.P] using t.le

lemma total_small {x : ℝ} (hx : 1000 ≤ x) :
    x^720 * Real.exp (24*x^2) * Real.exp (-x^4) ≤ 1/1000 := by
  have hx0 : 0 ≤ x := by linarith
  have h : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have h₂ : 1000 * x^2 ≤ x^3 := by
    have ht := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    linarith only [ht]
  have h₃ : x^3 ≤ x^4 := pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 4)
  have h₄ : x ≤ x^2 := by nlinarith
  have he : 720*x + 24*x^2 + -x^4 ≤ -x := by linarith only [h₂,h₃,h₄,hx0]
  apply le_trans (b:=(Real.exp x)^720 * Real.exp (24*x^2) * Real.exp (-x^4))
  · gcongr
  · rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    have hg : (720:ℕ)*x + 24*x^2 + -x^4 ≤ -x := by exact_mod_cast he
    apply le_trans (Real.exp_le_exp.mpr hg)
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (hx.trans h)

lemma domains (K : Type) [Field K] [Fintype K] {q : ℕ} (hk : Fintype.card K = q)
    (hq : 1000 ≤ q) :
    (Fintype.card (Fin 24 → Geo.Cell K):ℝ) *
      Fintype.card (Fin 24 → Finset (Geo.Dir K)) ≤
        (q:ℝ)^120 * Real.exp (24*(q:ℝ)^2) ∧
    (Fintype.card (Path K):ℝ) ≤ (q:ℝ)^120 * Real.exp (24*(q:ℝ)^2) := by
  have hd : Fintype.card (Geo.Dir K) ≤ q^2 := by
    rw [Geo.card_dir,hk,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  constructor
  · simp only [Geo.Cell,Fintype.card_fun,Fintype.card_fin,Fintype.card_finset,
      hk,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [←pow_mul]
      exact pow_le_pow_right₀ hp (by decide)
    · rw [←pow_mul]
      have v : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      apply le_trans (pow_le_pow_left₀ (by norm_num) v _)
      rw [←Real.exp_nat_mul,mul_one]
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num)
  · have hL : Fintype.card (Line K) ≤ q^5 := by
      unfold Line Space
      rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hk]
      exact (Nat.mul_le_mul_right (q^3) hd).trans (by rw [←pow_add])
    have hP : Fintype.card (Path K) ≤ q^120 := by
      unfold Path
      rw [Fintype.card_fun,Fintype.card_fin]
      exact (Nat.pow_le_pow_left hL 24).trans (by rw [←pow_mul])
    exact (show (Fintype.card (Path K):ℝ) ≤ (q:ℝ)^120 by exact_mod_cast hP).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

theorem failure (β : K) (size : Size q D) (he : 1 ≤ q) (hs : Fintype.card S = q)
    (hk : Fintype.card K = q) (hv : Fintype.card V = n q) (g : Good q D U)
    (deg : ∀ z, (univ.filter (G.Adj z)).card ≤ 2*D) (hq : 1000 ≤ q) :
    (draws S K q he U).P (fun η => ¬ Stats β (fun i : U => i.val) G η q D) ≤ 1/2 := by
  let L := draws S K q he U
  let A := fun z p (P : Fin 24 → Finset (Geo.Dir K)) (η : U → Draw S K) =>
    (∀ i, (P i).card ≤ 2) ∧
      (2:ℝ)^32 * d q / (b q:ℝ) * activation q^(∑ i, (P i).card) <
        (cells β (fun i : U => i.val) G η z p P:ℝ)
  let B := fun z l (η : U → Draw S K) =>
      16 * Position.weight q D < (lines β (fun i : U => i.val) η z l:ℝ)
  let F := fun (η : U → Draw S K) => ∃ z p P, A z p P η
  let H := fun (η : U → Draw S K) => ∃ z l, B z l η
  have sub : L.P (fun η => ¬Stats β (fun i : U => i.val) G η q D) ≤ L.P F + L.P H := by
    refine le_trans (Law.P_mono (D:=L) (F:=fun η => ¬Stats β (fun i : U => i.val) G η q D) (G:=fun η => F η ∨ H η) ?_) (L.P_or F H)
    intro η bad
    by_cases hf : F η
    · exact Or.inl hf
    by_cases hh : H η
    · exact Or.inr hh
    unfold F A at hf
    unfold H B at hh
    simp only [not_exists,not_and,not_lt] at hf hh
    exact False.elim (bad ⟨hf,hh⟩)
  have h1 (z : V) (p : Fin 24 → Geo.Cell K) :=
    L.P_const (A z p) (cell_fail β size he hs hk g deg z p)
  have h2 (z : V) := L.P_const (fun p η => ∃ P, A z p P η) (h1 z)
  have h3 := L.P_const (fun z η => ∃ p P, A z p P η) h2
  have h4 (z : V) := L.P_const (B z) (line_fail β size he hs g z)
  have h5 := L.P_const (fun z η => ∃ l, B z l η) h4
  have small (x : ℝ) (l : x ≤ (q:ℝ)^120 * Real.exp (24*(q:ℝ)^2)) :
      (Fintype.card V:ℝ) * (x * Real.exp (-(q:ℝ)^4)) ≤ 1/1000 := by
    rw [hv,n,Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right l (Real.exp_pos _).le) (by positivity)) ?_
    rw [←mul_assoc,←mul_assoc,← pow_add]
    exact total_small (by exact_mod_cast hq)
  have ds := domains K hk hq
  rw [← mul_assoc (Fintype.card (Fin 24 → Geo.Cell K):ℝ)] at h3
  exact sub.trans ((add_le_add (h3.trans (small _ ds.1)) (h5.trans (small _ ds.2))).trans
    (by norm_num))

end
end PL567.Lift
end
