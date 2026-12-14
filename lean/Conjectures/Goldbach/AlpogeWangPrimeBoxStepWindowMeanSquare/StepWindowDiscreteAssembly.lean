import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedCharacterCenteredParseval
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedProgressionWindowMultiplicity
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedUnitModelVariationBudget

open Finset
open scoped BigOperators
namespace StepWindowDiscreteAssembly

noncomputable section
open Classical

set_option maxHeartbeats 1000000 in
private def unitEmbedding (d : ℕ) : (ZMod d)ˣ ↪ ZMod d :=
  ⟨Units.val, Units.val_injective⟩

set_option maxHeartbeats 1000000 in
private def units (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  (Finset.univ : Finset (ZMod d)ˣ).map (unitEmbedding d)

set_option maxHeartbeats 1000000 in
private theorem mem_units {d : ℕ} [NeZero d] {z : ZMod d} :
    z ∈ units d ↔ IsUnit z := by
  constructor
  · intro hz
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
    exact u.isUnit
  · rintro ⟨u, rfl⟩
    exact Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩

set_option maxHeartbeats 1000000 in
private theorem units_card (d : ℕ) [NeZero d] : (units d).card = d.totient := by
  rw [units, Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient]

set_option maxHeartbeats 1000000 in
def row {β : Type*} [AddCommMonoid β] (h : ℕ) (f : ℤ → β) (s : ℤ) : β :=
  ∑ j ∈ Finset.range h, f (s+(j : ℤ))

set_option maxHeartbeats 1000000 in
private def residueRow {β : Type*} [AddCommMonoid β] (d h : ℕ) (f : ℤ → β)
    (s : ℤ) (r : ZMod d) : β :=
  row h (fun n => if (n : ZMod d) = r then f n else 0) s

set_option maxHeartbeats 1000000 in
private theorem characterRow {d : ℕ} [NeZero d] (h : ℕ) (v : ℤ →₀ ℂ) (s : ℤ)
    (χ : DirichletCharacter ℂ d) :
    (∑ r : (ZMod d)ˣ, χ (r : ZMod d) * residueRow d h v s r) =
      row h (fun n => χ (n : ZMod d) * v n) s := by
  simp only [residueRow, row, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hu : IsUnit ((s+(j : ℤ) : ℤ) : ZMod d)
  · obtain ⟨u, hu⟩ := hu
    rw [← hu, Finset.sum_eq_single u]
    · rw [if_pos rfl]
    · intro r _ hr
      rw [if_neg (fun he => hr (Units.val_injective he.symm)), mul_zero]
    · simp
  · rw [χ.map_nonunit hu, zero_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hn : ((s+(j : ℤ) : ℤ) : ZMod d) ≠ (r : ZMod d) :=
      fun he => hu (he.symm ▸ r.isUnit)
    rw [if_neg hn, mul_zero]

set_option maxHeartbeats 1000000 in
private theorem sq_norm_sub_add_bound (a b : ℂ) :
    ‖a+b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

set_option maxHeartbeats 1000000 in
private def starts (h : ℕ) (S : Finset ℤ) : Finset ℤ :=
  S.biUnion fun n => (Finset.range h).image fun j : ℕ => n-(j : ℤ)

set_option maxHeartbeats 1000000 in
private theorem row_zero {β : Type*} [AddCommMonoid β] {h : ℕ} {S : Finset ℤ}
    {f : ℤ → β} {s : ℤ} (hf : ∀ n, n ∉ S → f n = 0) (hs : s ∉ starts h S) :
    row h f s = 0 := by
  refine Finset.sum_eq_zero fun j hj => hf _ ?_
  intro hjS
  exact hs (Finset.mem_biUnion.mpr ⟨_, hjS, Finset.mem_image.mpr ⟨j, hj, by abel⟩⟩)

set_option maxHeartbeats 1000000 in
theorem unitProgressionEnergy (d H : ℕ) [NeZero d] (v : ℤ →₀ ℂ) (ρ : ℤ →₀ ℝ) (E : ℝ)
    (hE : (∑ χ : DirichletCharacter ℂ d,
      ∑' s : ℤ, ‖row (d*H) (fun n => χ (n : ZMod d)*v n) s -
        (if χ = 1 then ((row (d*H) ρ s : ℝ) : ℂ) else 0)‖^2) ≤ (d.totient : ℝ)*E) :
    let D := fun n : ℤ => v n-((d : ℂ)/(d.totient : ℂ))*(ρ n : ℂ)
    (∑' s : ℤ, if IsUnit (s : ZMod d) then
      ‖∑ j ∈ Finset.range H, D (s+(d : ℤ)*(j : ℤ))‖^2 else 0) ≤
      2*E/(d : ℝ) + 2*(d : ℝ)^2*(H : ℝ)*(∑' n : ℤ, |ρ (n+1)-ρ n|)^2/(d.totient : ℝ) := by
  classical
  dsimp only
  let h := d*H
  let S := v.support ∪ ρ.support
  let T := starts h S
  let R := units d
  let a := v - ((d : ℂ)/(d.totient : ℂ)) •
    ρ.mapRange (fun x : ℝ => (x : ℂ)) (by simp)
  let c (s : ℤ) (r : (ZMod d)ˣ) : ℂ :=
    residueRow d h v s r - ((row h ρ s : ℝ) : ℂ)/(d.totient : ℂ)
  let b (s : ℤ) (r : (ZMod d)ˣ) : ℝ :=
    ((d : ℝ) * residueRow d h ρ s r - row h ρ s)/(d.totient : ℝ)
  let er (s : ℤ) (χ : DirichletCharacter ℂ d) : ℝ :=
    ‖row h (fun n => χ (n : ZMod d)*v n) s -
        (if χ = 1 then ((row h ρ s : ℝ) : ℂ) else 0)‖^2
  have aeval (n : ℤ) : a n = v n-((d : ℂ)/(d.totient : ℂ))*(ρ n : ℂ) := by
    simp [a]
  have hv0 (n : ℤ) (hn : n ∉ S) : v n = 0 :=
    Finsupp.notMem_support_iff.mp (fun hm => hn (Finset.mem_union_left _ hm))
  have hr0 (n : ℤ) (hn : n ∉ S) : ρ n = 0 :=
    Finsupp.notMem_support_iff.mp (fun hm => hn (Finset.mem_union_right _ hm))
  have ha0 (n : ℤ) (hn : n ∉ S) : a n = 0 := by simp [aeval, hv0 n hn, hr0 n hn]
  have rt0 {s : ℤ} (hs : s ∉ T) : row h ρ s = 0 := row_zero hr0 hs
  have rv0 {s : ℤ} (hs : s ∉ T) (r : ZMod d) : residueRow d h v s r = 0 :=
    row_zero (fun n hn => by simp [hv0 n hn]) hs
  have rr0 {s : ℤ} (hs : s ∉ T) (r : ZMod d) : residueRow d h ρ s r = 0 :=
    row_zero (fun n hn => by simp [hr0 n hn]) hs
  have ra0 {s : ℤ} (hs : s ∉ T) (r : ZMod d) : residueRow d h a s r = 0 :=
    row_zero (fun n hn => by simp [ha0 n hn]) hs
  have re0 {s : ℤ} (hs : s ∉ T) (χ : DirichletCharacter ℂ d) : er s χ = 0 := by
    have hl : row h (fun n => χ (n : ZMod d)*v n) s = 0 :=
      row_zero (fun n hn => by simp [hv0 n hn]) hs
    simp [er, hl, rt0 hs]
  have charrow (s : ℤ) :
      (∑ r : (ZMod d)ˣ, ‖c s r‖^2) =
        (∑ χ : DirichletCharacter ℂ d, er s χ)/(d.totient : ℝ) := by
    have hh := Conjectures.Goldbach.StepWindowOwnedCharacterCenteredParseval
      d (fun r => residueRow d h v s r) ((row h ρ s : ℝ) : ℂ)
    dsimp only [c, er]
    rw [hh]
    congr 1
    exact Finset.sum_congr rfl fun χ _ => by rw [characterRow h v s χ]
  have hph : (0 : ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have char_bound : (∑ s ∈ T, ∑ r : (ZMod d)ˣ, ‖c s r‖^2) ≤ E := by
    simp_rw [charrow, ← Finset.sum_div]
    rw [Finset.sum_comm]
    apply (div_le_iff₀ hph).mpr
    have eq (χ : DirichletCharacter ℂ d) : (∑' s : ℤ, er s χ) = ∑ s ∈ T, er s χ :=
      tsum_eq_sum (fun s hs => re0 hs χ)
    simp_rw [← eq]
    simpa only [mul_comm (d.totient : ℝ)] using hE
  have castrow (s : ℤ) (r : ZMod d) :
      ((residueRow d h ρ s r : ℝ) : ℂ) = residueRow d h (fun n => (ρ n : ℂ)) s r := by
    simp only [residueRow, row, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
  have row_diff (s : ℤ) (r : (ZMod d)ˣ) :
      residueRow d h a s r = c s r - (b s r : ℂ) := by
    calc
      _ = residueRow d h v s r - (d : ℂ)/(d.totient : ℂ) * ((residueRow d h ρ s r : ℝ) : ℂ) := by
        simp_rw [castrow, residueRow, row, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          split <;> simp [aeval, *]
      _ = _ := by
        push_cast [b, c]
        ring
  let V := ∑' n : ℤ, |ρ (n+1)-ρ n|
  have var : (∑ s ∈ T, ∑ r : (ZMod d)ˣ, (b s r)^2) ≤
      (d : ℝ)^2 * ((d*H : ℕ) : ℝ) * V^2 / (d.totient : ℝ) := by
    have hn : R.Nonempty := Finset.card_pos.mp (by
      change 0 < (units d).card
      rw [units_card]
      exact Nat.totient_pos.mpr (NeZero.pos d))
    have hh := Conjectures.Goldbach.StepWindowOwnedUnitModelVariationBudget d H R ρ hn
    have eq (s : ℤ) :
        (∑ r ∈ R, (((d : ℝ)*residueRow d h ρ s r - row h ρ s)/(R.card : ℝ))^2) =
          ∑ r : (ZMod d)ˣ, (b s r)^2 := by
      have hcard : R.card = d.totient := units_card d
      rw [hcard]
      change (∑ r ∈ (Finset.univ : Finset (ZMod d)ˣ).map (unitEmbedding d),
          (((d : ℝ)*residueRow d h ρ s r - row h ρ s)/(d.totient : ℝ))^2) = _
      rw [Finset.sum_map]
      rfl
    have hh' : (∑' s : ℤ, ∑ r ∈ R,
        (((d : ℝ)*residueRow d h ρ s r - row h ρ s)/(R.card : ℝ))^2) ≤
        (d : ℝ)^2 * ((d*H : ℕ) : ℝ) * V^2 / (R.card : ℝ) := hh
    have hcard : R.card = d.totient := units_card d
    rw [tsum_congr eq] at hh'
    have hf : (∑' s : ℤ, ∑ r : (ZMod d)ˣ, (b s r)^2) =
        ∑ s ∈ T, ∑ r : (ZMod d)ˣ, (b s r)^2 :=
      tsum_eq_sum (fun s hs => Finset.sum_eq_zero fun r _ => by simp [b, rr0 hs _, rt0 hs])
    rwa [hf, hcard] at hh'
  have point (s : ℤ) (r : (ZMod d)ˣ) :
      ‖residueRow d h a s r‖^2 ≤ 2*‖c s r‖^2 + 2*(b s r)^2 := by
    rw [row_diff, sub_eq_add_neg]
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      sq_norm_sub_add_bound (c s r) (-(b s r : ℂ))
  have assembled : (∑ s ∈ T, ∑ r : (ZMod d)ˣ, ‖residueRow d h a s r‖^2) ≤
      2*E + 2*((d : ℝ)^2 * ((d*H : ℕ) : ℝ) * V^2 / (d.totient : ℝ)) := by
    calc
      _ ≤ ∑ s ∈ T, ∑ r : (ZMod d)ˣ, (2*‖c s r‖^2 + 2*(b s r)^2) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r _ => point s r
      _ ≤ _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith only [var, char_bound]
  have mulh := Conjectures.Goldbach.StepWindowOwnedProgressionWindowMultiplicity d H R a
  have mulh' : (∑ s ∈ T, ∑ r : (ZMod d)ˣ, ‖residueRow d h a s r‖^2) =
      (d : ℝ) * ∑' s : ℤ, if IsUnit (s : ZMod d) then
        ‖∑ j ∈ Finset.range H, a (s+(d : ℤ)*(j : ℤ))‖^2 else 0 := by
    have eq0 (s : ℤ) (hs : s ∉ T) :
        (∑ r : (ZMod d)ˣ, ‖residueRow d h a s r‖^2) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [ra0 hs _]
    have hf : (∑' s : ℤ, ∑ r : (ZMod d)ˣ, ‖residueRow d h a s r‖^2) =
        ∑ s ∈ T, ∑ r : (ZMod d)ˣ, ‖residueRow d h a s r‖^2 := tsum_eq_sum eq0
    have eq (s : ℤ) : (∑ r ∈ R, ‖residueRow d h a s r‖^2) =
        ∑ r : (ZMod d)ˣ, ‖residueRow d h a s r‖^2 := by
      change (∑ r ∈ (Finset.univ : Finset (ZMod d)ˣ).map (unitEmbedding d),
        ‖residueRow d h a s r‖^2) = _
      rw [Finset.sum_map]
      rfl
    change (∑' s : ℤ, ∑ r ∈ R, ‖residueRow d h a s r‖^2) =
      (d : ℝ) * ∑' s : ℤ, if (s : ZMod d) ∈ units d then
        ‖∑ j ∈ Finset.range H, a (s+(d : ℤ)*(j : ℤ))‖^2 else 0 at mulh
    simp_rw [mem_units] at mulh
    rwa [tsum_congr eq, hf] at mulh
  rw [mulh'] at assembled
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have en : (∑' s : ℤ, if IsUnit (s : ZMod d) then
      ‖∑ j ∈ Finset.range H, a (s+(d : ℤ)*(j : ℤ))‖^2 else 0) ≤
      (2*E + 2*((d : ℝ)^2 * ((d*H : ℕ) : ℝ) * V^2 / (d.totient : ℝ)))/(d : ℝ) := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm _ (d : ℝ)]
    exact assembled
  simp only [aeval] at en
  refine en.trans_eq ?_
  unfold V
  push_cast
  field_simp [hd.ne', hph.ne']
  <;> ring

end
end StepWindowDiscreteAssembly
