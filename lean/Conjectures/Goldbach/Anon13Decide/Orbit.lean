import Mathlib
import Conjectures.Erdos.SkolemActiveSubsum
import Conjectures.Erdos.SkolemOrbitContact
import Conjectures.Erdos.SkolemExplicitHeightGap

namespace SkBound
open Height
def Radical : Prop := (by
  classical
  exact
    ∃ A B : ℕ × ℕ → ℕ, Computable A ∧ Computable B ∧
    ∀ m b : ℕ, 2 ≤ m → 1 ≤ b → ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ b → ∀ y : Fin m → K, (∀ i, y i ≠ 0) →
    (∑ i, y i) = 0 →
    (∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, y i) ≠ 0) →
    let e := (Module.finrank ℚ K : ℝ)
    ∃ T : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ T ↔ ∃ i j, w (y i) ≠ w (y j)) ∧
      Height.logHeight y / e ≤ (A (m,b) : ℝ) *
        (Real.log |(NumberField.discr K : ℝ)| / e +
        ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) + (B (m,b) : ℝ))

def gap (D : ℕ) := D * (2 * 6^D + 1)^(D+1)

lemma gap_comp : Computable gap := by
  apply Primrec.to_comp
  unfold gap
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  repeat' first | exact Primrec.id | exact Primrec.const _ | apply Primrec.nat_add.comp
                | apply Primrec.nat_mul.comp | apply hp.comp

def cap (A B : ℕ × ℕ → ℕ) (k : ℕ) :=
  ∑ m ∈ Finset.range (k+1), (A (m,k.factorial) + B (m,k.factorial))

open Computable in
lemma cap_comp {A B : ℕ × ℕ → ℕ} (hA : Computable A) (hB : Computable B)
    (hf : Computable Nat.factorial) : Computable (cap A B) := by
    have step : Computable₂ (fun (k : ℕ) (p : ℕ × ℕ) =>
        p.2 + (A (p.1,k.factorial) + B (p.1,k.factorial))) :=
      (Primrec.nat_add.to_comp.comp (snd.comp snd)
        (Primrec.nat_add.to_comp.comp (hA.comp ((fst.comp snd).pair (hf.comp fst)))
          (hB.comp ((fst.comp snd).pair (hf.comp fst))))).to₂
    refine (Computable.nat_rec Primrec.succ.to_comp (Computable.const 0) step).of_eq fun k => ?_
    suffices ∀ l : ℕ, Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + (A (y,k.factorial) + B (y,k.factorial))) l =
        ∑ m ∈ Finset.range l, (A (m,k.factorial) + B (m,k.factorial)) from this (k+1)
    intro l
    induction l with
    | zero => simp
    | succ l ih => simp only [ih, Finset.sum_range_succ]

variable {K : Type} [Field K] [NumberField K]

lemma ratio {m n : ℕ} {a b : Fin m → K} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (i j : Fin m) :
    (n : ℝ) * logHeight₁ (a i / a j) ≤
    logHeight (fun t => b t * a t ^ n) + (logHeight₁ (b j) + logHeight₁ (b i)) := by
  let y := fun t => b t * a t ^ n
  have ht : logHeight₁ (y i / y j) ≤ logHeight y := by
    rw [logHeight₁_div_eq_logHeight]
    have he : ![y i, y j] = y ∘ ![i,j] := by funext t; fin_cases t <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have he : (a i / a j)^n = y i / y j * (b j * (b i)⁻¹) := by
    dsimp [y]
    rw [div_pow]
    field_simp [hb, ha]
  rw [← logHeight₁_pow, he]
  refine (logHeight₁_mul_le _ _).trans (add_le_add ht ?_)
  simpa only [logHeight₁_inv] using logHeight₁_mul_le (b j) (b i)⁻¹

lemma index_from_height {m n D : ℕ} (hD : 1 ≤ D) (hd : Module.finrank ℚ K ≤ D)
    (hm : 2 ≤ m) (a b : Fin m → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hs : ∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → a i ^ q ≠ a j ^ q)
    (X Y : ℝ) (hX : ∀ i, logHeight₁ (b i) ≤ (Module.finrank ℚ K : ℝ) * X)
    (hY : logHeight (fun t => b t * a t ^ n) / (Module.finrank ℚ K : ℝ) ≤ Y) :
    (n : ℝ) ≤ (gap D : ℝ) * (Y + 2*X) := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hi : i ≠ j := by simp [i,j]
  have hgap : (Module.finrank ℚ K : ℝ) ≤ (gap D : ℝ) * logHeight₁ (a i / a j) := by
    apply Conjectures.Erdos.SkolemExplicitHeightGap D hD K hd _ (div_ne_zero (ha i) (ha j))
    intro q hq he
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero q (ha j))] at he
    exact hs i j hi q hq he
  let e := (Module.finrank ℚ K : ℝ)
  have he : 0 < e := by unfold e; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hu := (div_le_iff₀ he).mp hY
  have hr := ratio (n := n) ha hb i j
  apply le_of_mul_le_mul_right _ he
  calc
    _ ≤ (n:ℝ) * ((gap D : ℝ) * logHeight₁ (a i / a j)) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = (gap D : ℝ) * (n * logHeight₁ (a i / a j)) := by ring
    _ ≤ (gap D : ℝ) * (Y * e + (e*X + e*X)) :=
      mul_le_mul_of_nonneg_left (hr.trans (add_le_add hu (add_le_add (hX j) (hX i)))) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem orbit (hr : Radical) (hf : Computable Nat.factorial) :
    ∃ F : ℕ → ℕ, Computable F ∧ ∀ k : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ k.factorial →
    ∀ s n : ℕ, s ≤ k → ∀ a b : Fin s → K, (∀ i, a i ≠ 0) →
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → a i ^ q ≠ a j ^ q) →
    (∑ i, b i * a i ^ n) = 0 → (∃ i, b i ≠ 0) →
    ∀ X : ℝ, 1 ≤ X →
    let e := (Module.finrank ℚ K : ℝ)
    Real.log |(NumberField.discr K : ℝ)| ≤ e * X →
    (∀ i, logHeight₁ (a i) ≤ e * X ∧ logHeight₁ (b i) ≤ e * X) →
    (n : ℝ) ≤ F k * X := by
  classical
  obtain ⟨A,B,hA,hB,H⟩ := hr
  let U := cap A B
  have hU : Computable U := cap_comp hA hB hf
  refine ⟨fun k => gap k.factorial * (U k * (1 + 4*k) + U k + 2), ?_, ?_⟩
  · repeat' first | exact Computable.id | exact Computable.const _ | exact hU
                  | exact gap_comp.comp hf | apply Primrec.nat_add.to_comp.comp
                  | apply Primrec.nat_mul.to_comp.comp
  intro k K _ _ hd s n hsk a b ha hs hz hb X hX e hdsc hbd
  have he : 0 < e := by unfold e; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hx : 0 ≤ X := by linarith
  let y := fun i => b i * a i ^ n
  obtain ⟨m,hm,hms,f,hne,hz',hmin⟩ := Conjectures.Erdos.SkolemActiveSubsum K s y hz
    (by obtain ⟨i,hi⟩ := hb; exact ⟨i, mul_ne_zero hi (pow_ne_zero _ (ha i))⟩)
  have hmk := hms.trans hsk
  have hb' (i : Fin m) : b (f i) ≠ 0 := left_ne_zero_of_mul (hne i)
  obtain ⟨T,hT,ht⟩ := H m k.factorial hm (Nat.factorial_pos _) K hd
    (fun i => y (f i)) hne hz' hmin
  have hc := Conjectures.Erdos.SkolemOrbitContact K m n (fun i => a (f i))
    (fun i => b (f i)) (fun i => ⟨ha _,hb' i⟩) T (fun w hw => (hT w).mp hw)
  have hsum : (∑ i : Fin m, (logHeight₁ (a (f i)) + logHeight₁ (b (f i)))) ≤
      (k : ℝ) * (e*X + e*X) := by
    calc
      _ ≤ ∑ _i : Fin m, (e*X + e*X) := Finset.sum_le_sum fun i _ =>
        (add_le_add (hbd _).1 (hbd _).2)
      _ = (m : ℝ) * (e*X + e*X) := by simp [mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) (by positivity)
  have ht' : (∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) ≤
      4 * k * X := by
    rw [← Finset.sum_div, div_le_iff₀ he]
    exact hc.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)).trans
      (by apply le_of_eq; ring))
  have ha' : A (m,k.factorial) + B (m,k.factorial) ≤ U k :=
    Finset.single_le_sum (f := fun t => A (t,k.factorial) + B (t,k.factorial))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
  have hA' : (A (m,k.factorial) : ℝ) ≤ U k := by exact_mod_cast (show A (m,k.factorial) ≤ U k by omega)
  have hB' : (B (m,k.factorial) : ℝ) ≤ U k := by exact_mod_cast (show B (m,k.factorial) ≤ U k by omega)
  have hd' : Real.log |(NumberField.discr K : ℝ)| / e ≤ X :=
    (div_le_iff₀ he).mpr (hdsc.trans_eq (mul_comm e X))
  have hy : logHeight (fun i => y (f i)) / e ≤
      U k * (X + 4*k*X) + U k * X := by
    refine ht.trans (add_le_add ?_ (hB'.trans (le_mul_of_one_le_right (by positivity) hX)))
    exact (mul_le_mul_of_nonneg_left (add_le_add hd' ht') (by positivity)).trans
      (mul_le_mul_of_nonneg_right hA' (by positivity))
  have h := index_from_height (n := n) (Nat.factorial_pos _) hd hm
    (fun i => a (f i)) (fun i => b (f i)) (fun i => ha _) hb'
    (fun i j hij => hs _ _ (f.injective.ne hij)) X _ (fun i => (hbd _).2) hy
  exact h.trans_eq (by push_cast; ring)

end SkBound
