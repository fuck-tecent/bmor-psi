import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfileDiff

/-! A rectangular step approximation with total coefficient mass independent
of the mesh. The proof telescopes one direction at a time on coordinate faces. -/

noncomputable section
open Finset Filter
open scoped Topology Classical
namespace TDAP.Geo.Grid

abbrev Family := ℕ → Quad → ℂ

def gateAt (i : Fin 4) (s : Set ℝ) (f : Family) : Family :=
  fun n x => if x i ∈ s then f n x else 0

inductive Steps (S : Finset ℕ) : Family → ℝ → Prop
  | base (b : ℕ → ℂ) (B : ℝ) (hb : 0 ≤ B) (h : ∀ n ∈ S, ‖b n‖ ≤ B) :
      Steps S (fun n _ => b n) B
  | add {f g : Family} {B C : ℝ} (hf : Steps S f B) (hg : Steps S g C) :
      Steps S (fun n x => f n x + g n x) (B+C)
  | gate (i : Fin 4) (s : Set ℝ) (hs : MeasurableSet s)
      {f : Family} {B : ℝ} (hf : Steps S f B) :
      Steps S (gateAt i s f) B

def coord (N m : ℕ) : ℝ := m / (N:ℝ) - 10

def level (N : ℕ) (x : ℝ) : ℕ := ⌊(x + 10) * N⌋₊

def roundAt (N : ℕ) (s : Finset (Fin 4)) (x : Quad) : Quad :=
  fun i => if i ∈ s then coord N (min (20*N) (level N (x i))) else 0

private lemma coord_range {N m : ℕ} (hN : 0 < N) (hm : m ≤ 20*N) :
    coord N m ∈ Set.Icc (-10:ℝ) 10 := by
  have he : (m:ℝ) ≤ 20 * N := by exact_mod_cast hm
  have h : (m:ℝ)/N ≤ 20 := (div_le_iff₀ (by positivity)).2 he
  have hz : 0 ≤ (m:ℝ)/N := by positivity
  exact ⟨by unfold coord; linarith, by unfold coord; linarith⟩

theorem round_tendsto {x : Quad} (hx : x ∈ region) :
    Tendsto (fun N : ℕ => roundAt N univ x) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr (fun i => ?_)
  have h : -10 ≤ x i ∧ x i ≤ 10 := abs_le.mp (hx i)
  have he (N : ℕ) : level N (x i) ≤ 20*N := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ht := (tendsto_nat_floor_mul_div_atTop (a:=x i+10) (by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simp only [roundAt, mem_univ, ite_true, min_eq_right (he _)]
  simpa only [coord, level, Function.comp_def, add_sub_cancel_right] using ht.sub_const 10

private lemma push_coord {s : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ s) (x : Quad) (N : ℕ) :
    roundAt N (insert i s) x = roundAt N s x +
      Pi.single i (coord N (min (20*N) (level N (x i)))) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [roundAt,hi]
  · simp [roundAt,h]

private def capAt (s : Finset (Fin 4)) (i : Fin 4) (N m : ℕ) (f : Family) : Family :=
  fun n x => f n (roundAt N s x + Pi.single i (coord N (min m (level N (x i)))))

private theorem cap_step (s : Finset (Fin 4)) (i : Fin 4) (N m : ℕ) (f : Family) :
    capAt s i N (m+1) f = fun n x => capAt s i N m f n x +
      gateAt i {t : ℝ | m+1 ≤ level N t} (fun n x => f n (roundAt N s x + Pi.single i (coord N (m+1))) -
        f n (roundAt N s x + Pi.single i (coord N m))) n x := by
  funext n x
  simp only [capAt,gateAt,Set.mem_ofPred_eq]
  split
  · rename_i h
    rw [min_eq_left h, min_eq_left (show m ≤ level N (x i) by omega)]
    abel
  · rename_i h
    rw [min_eq_right (show level N (x i) ≤ m+1 by omega),
      min_eq_right (show level N (x i) ≤ m by omega), add_zero]

theorem steps (S : Finset ℕ) {N : ℕ} (hN : 0 < N) (s : Finset (Fin 4))
    (f : Family) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ n ∈ S, Smooth s (f n) M) :
    Steps S (fun n x => f n (roundAt N s x)) (M * 21^s.card) := by
  induction s using Finset.induction_on generalizing M f with
  | empty =>
    have he (x : Quad) : roundAt N ∅ x = 0 := by ext i; simp [roundAt]
    simp only [he,card_empty,pow_zero,mul_one]
    exact Steps.base _ M hM fun n hn => (hf n hn).value (by simp [face])
  | @insert i s hi ih =>
    have hcap (m : ℕ) (hm : m ≤ 20*N) :
        Steps S (capAt s i N m f) (M * 21^s.card + (m:ℝ) * (M * (1/N) * 21^s.card)) := by
      induction m with
      | zero =>
        simp only [Nat.cast_zero,zero_mul,add_zero]
        exact ih (fun n x => f n (x + Pi.single i (coord N 0))) M hM
          (fun n hn => (hf n hn).shift hi (coord_range hN hm))
      | succ m ihm =>
        let g : Family := fun n x => f n (x + Pi.single i (coord N (m+1))) -
          f n (x + Pi.single i (coord N m))
        have hdiff : coord N (m+1) - coord N m = 1/(N:ℝ) := by
          unfold coord
          push_cast
          ring
        have hg : ∀ n ∈ S, Smooth s (g n) (M * (1/N)) := by
          intro n hn
          rw [← hdiff]
          exact (hf n hn).delta hi (coord_range hN (by omega)) (coord_range hN hm)
            (sub_nonneg.mp (by rw [hdiff]; positivity))
        have hs : MeasurableSet {t : ℝ | m+1 ≤ level N t} := by
          exact measurableSet_le measurable_const (by unfold level; fun_prop)
        rw [cap_step, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact (ihm (by omega)).add (Steps.gate i _ hs (ih g _ (by positivity) hg))
    have h := hcap (20*N) le_rfl
    have hid : M * 21^s.card + ((20*N:ℕ):ℝ) * (M * (1/N) * 21^s.card) =
        M * 21^(insert i s).card := by
      rw [card_insert_of_notMem hi, pow_succ]
      push_cast
      field_simp
      ring
    rw [hid] at h
    simp_rw [push_coord hi]
    exact h

end TDAP.Geo.Grid
end
