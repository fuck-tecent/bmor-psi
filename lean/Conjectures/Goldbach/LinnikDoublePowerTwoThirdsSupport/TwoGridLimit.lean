import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsDigital
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoLayerZero
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoLayerPrices

/- TwoGridLimit -/
section

/-! Select a single modulus for all 45 positive thresholds and the
initial band. The limit in N is taken only after this choice. -/

namespace Lin2.Grid
open Filter Finset LinnikK3Outside.SteppedVariance
noncomputable section

variable {W : ℕ → ℝ}

def fitsRow (W : ℕ → ℝ) (δ : ℝ) (t : Layer) (H N : ℕ) : Prop :=
  energy N (minor H N ∩ band (len N) (t.radius / (10000:ℝ))) (wave W N (len N) (prime N))
    ≤ (fee t.row:ℝ) / 10^9 + δ

theorem row_fits (hW : ∃ C, ∀ n, |W n| ≤ C) {δ : ℝ} (hd : 0 < δ)
    {t : Layer} (ht : t ∈ table) : Uniform W (fun H _ N => fitsRow W δ t H N) := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows_ok t ht)
  have hv := Tag.Row.fastOK_valid h.1
  have hk : 0 < t.row.K := lt_of_lt_of_le (by have := hv.1; omega) hv.2.1
  have hsize : t.row.alpha ≤ t.level / (240:ℝ) := by
    unfold Tag.Row.alpha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (of_decide_eq_true h.2 : t.row.A * 240 ≤ t.level * t.row.K)
  have hmem : (t.level, t.radius) ∈ angles := List.mem_map.mpr ⟨t, ht, rfl⟩
  have htest := (Pressure.angle_digital _ hmem).mono hsize
  obtain ⟨Y,hY⟩ := row_price hW hv (arg_mem hv).1 (arg_mem hv).2 htest hd
  refine ⟨Y, ?_⟩
  intro H _ hw hf
  filter_upwards [hY H hw hf] with N hn
  exact hn.trans (add_le_add (charge_le h.1) le_rfl)

private theorem all_rows {δ : ℝ} (xs : List Layer)
    (h : ∀ t ∈ xs, Uniform W (fun H _ N => fitsRow W δ t H N)) :
    Uniform W (fun H _ N => ∀ t ∈ xs, fitsRow W δ t H N) := by
  induction xs with
  | nil => exact ⟨0, fun _ _ _ _ => Eventually.of_forall (fun _ _ h => by contradiction)⟩
  | cons x xs ih =>
    obtain ⟨Y,hY⟩ := h x List.mem_cons_self
    obtain ⟨Z,hZ⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    refine ⟨max Y Z, ?_⟩
    intro H _ hw hf
    filter_upwards [hY H hw (fun p hp h => hf p hp (le_max_of_le_left h)),
                    hZ H hw (fun p hp h => hf p hp (le_max_of_le_right h))] with N h1 h2
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h1
    · exact h2 t ht

private theorem layer_rows {H N : ℕ} {δ : ℝ} {xs : List Layer}
    (h0 : energy N (minor H N ∩ band (len N) 0) (wave W N (len N) (prime N)) ≤ 3.315538126 + δ)
    (hp : ∀ t ∈ xs, fitsRow W δ t H N) (i : ℕ) (hi : i ∈ range (xs.length+1)) :
    energy N (minor H N ∩ band (len N) (radius xs i)) (wave W N (len N) (prime N))
      ≤ amount xs i + δ := by
  cases i with
  | zero =>
    rw [radius_zero]
    convert h0 using 2
    norm_num [amount, feeNat]
  | succ i =>
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ (mem_range.mp hi)
    simpa only [radius, amount, radiusNat, feeNat, List.getElem?_eq_getElem hi', fitsRow]
      using hp xs[i] (List.getElem_mem hi')

theorem signal_bound (hW : ∃ C, ∀ n, |W n| ≤ C) :
    Uniform W (fun _ _ N => mass N (cap N (len N)) (signal W (1/50) N (len N)) ≤ 1.4996) := by
  have hd : (0:ℝ) < 1/10000 := by norm_num
  obtain ⟨Y,hY⟩ := zero_price hW hd
  obtain ⟨Z,hZ⟩ := all_rows (W := W) (δ := 1/10000) table (fun _ ht => row_fits hW hd ht)
  refine ⟨max Y Z, ?_⟩
  intro H _ hw hf
  filter_upwards [hY H hw (fun p hp h => hf p hp (le_max_of_le_left h)),
                  hZ H hw (fun p hp h => hf p hp (le_max_of_le_right h))] with N h1 h2
  have hc : Continuous (wave W N (len N) (prime N)) := continuous_sharpSum _ _
  have hl := priced hc (minor_subset H N) N (len N) _ (layer_rows h1.2 h2)
  have ht : Continuous (fun x => tilt (1/50) (len N) x * wave W N (len N) (prime N) x) :=
    (continuous_tilt _ _).mul hc
  rw [signal_parseval, ← energy_split H N ht]
  linarith only [hl, h1.1]

end
end Lin2.Grid

end
