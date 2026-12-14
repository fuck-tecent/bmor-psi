import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.LayerError
open Finset
namespace Estermann
noncomputable section

def boxError (q f L H a b : ℕ) : ℝ := ∑ x ∈ Ioc L H, rowError q f a b x

theorem row_zero {x q f a b : ℕ} (hn : ¬ x.gcd q ∣ f) :
    rowError q f a b x = 0 := by
  have hh : rowHits q f a b x = 0 := by
    apply sum_eq_zero
    intro y _
    exact ite_eq_right (fun h => hn (gcd_dvd_shift h))
  simp [rowError,hh,rowWeight,hn]

theorem split_layers {q f : ℕ} (hq : 0 < q) (L H a b : ℕ) :
    boxError q f L H a b = ∑ g ∈ (q.gcd f).divisors,
      ∑ x ∈ (Ioc L H).filter (fun x => x.gcd q = g), rowError q f a b x := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hd : x.gcd q ∣ f
  · have hmem : x.gcd q ∈ (q.gcd f).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.gcd_dvd_right x q) hd, (Nat.gcd_pos_of_pos_left f hq).ne'⟩
    simp [hmem]
  · simp [row_zero hd]

theorem short_boxes (f : ℕ) (hf : 0 < f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ q L H a b : ℕ, 0 < q → H ≤ L+q →
      |boxError q f L H a b| ≤ A*(q:ℝ)^(1/2+δ:ℝ) := by
  obtain ⟨C,hC,hrect⟩ := unit_rectangle δ hδ
  refine ⟨(f+1:ℝ)*C*Real.sqrt f, by positivity, ?_⟩
  intro q L H a b hq hlen
  let S := (q.gcd f).divisors
  let p := (1/2+δ:ℝ)
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hb (g : ℕ) (hg : g ∈ S) :
      |∑ x ∈ (Ioc L H).filter (fun x => x.gcd q = g), rowError q f a b x| ≤ C*(q:ℝ)^p*Real.sqrt f := by
    have hgd := (Nat.mem_divisors.mp hg).1
    have hgq := hgd.trans (Nat.gcd_dvd_left q f)
    have hgf := hgd.trans (Nat.gcd_dvd_right q f)
    obtain ⟨Q,hQe⟩ := hgq
    obtain ⟨s,hse⟩ := hgf
    have hg0 : 0 < g := by by_contra! hz; simp [show g=0 by omega] at hQe; omega
    have hQ : 0 < Q := by by_contra! hz; simp [show Q=0 by omega] at hQe; omega
    have hs : 0 < s := by by_contra! hz; simp [show s=0 by omega] at hse; omega
    let : NeZero Q := ⟨hQ.ne'⟩
    have hw : (Icc (L/g+1) (H/g)).card ≤ Q := by
      have := scaled_width hg0 (show H ≤ L+g*Q by omega)
      rw [Nat.card_Ioc] at this
      rw [Nat.card_Icc]
      omega
    have ht := hrect Q s (L/g+1) (H/g) a b hs hw
    rw [hQe,hse,layer_error hg0 hQ]
    apply ht.trans
    have h1 : (Q:ℝ) ≤ (g*Q:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left Q hg0
    have h2 : (s:ℝ) ≤ (g*s:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left s hg0
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hp) hC.le)
      (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity)
  have hsize : (S.card : ℝ) ≤ (f+1:ℝ) := by
    have := (Nat.card_divisors_le_self (q.gcd f)).trans (Nat.gcd_le_right q hf)
    change S.card ≤ f at this
    exact_mod_cast (show S.card ≤ f+1 by omega)
  rw [split_layers hq]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ S, C*(q:ℝ)^p*Real.sqrt f := sum_le_sum hb
    _ = (S.card:ℝ)*(C*(q:ℝ)^p*Real.sqrt f) := by simp
    _ ≤ (f+1:ℝ)*(C*(q:ℝ)^p*Real.sqrt f) := mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = _ := by dsimp [p]; ring
end
end Estermann
