import Conjectures.Goldbach.Hx1454Exceptions.Part013
import Conjectures.Goldbach.Hx1454Exceptions.Part015
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.FixedEnergy -/
section
namespace HXEX19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def phase (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (ρ a : ℕ → ℂ)
    (m s : ℕ) : ℂ :=
  ∑ i ∈ J, ρ i * a s * fourier (m:ℤ) (s • θ i)

noncomputable def charge (J S : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (Z B : ℝ)
    (s : ℕ) : ℝ :=
  32 * Z * B^2 * ∑ i ∈ J, (((J ×ˢ S).filter (fun q =>
      ‖s • θ i - q.2 • θ q.1‖ ≤ 1/(8*Z))).card:ℝ)

variable {Z B : ℝ} {J E S : Finset ℕ} {ρ a : ℕ → ℂ}

theorem phase_energy (θ : ℕ → AddCircle (1:ℝ)) (hz : 1 ≤ Z)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) (T : Finset ℕ) (ht : T ⊆ S) :
    (∑ m ∈ E, ‖∑ s ∈ T, phase J θ ρ a m s‖^2) ≤ ∑ s ∈ T, charge J S θ Z B s := by
  let x (p : ℕ × ℕ) := p.2 • θ p.1
  let w (p : ℕ × ℕ) := ρ p.1 * a p.2
  have hw : ∀ p ∈ J ×ˢ T, ‖w p‖ ≤ B := by
    intro p hp
    obtain ⟨hi,hs⟩ := mem_product.mp hp
    unfold w
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ _ hi)).trans (ha _ (ht hs))
  have h := large_sieve (J ×ˢ T) x w E hz hw hm
  simp only [sum_product_right] at h
  apply h.trans
  unfold charge
  rw [← mul_sum]
  have hz' := zero_lt_one.trans_le hz
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => sum_le_sum fun i _ => ?_)
    (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).1,ht (mem_product.mp hp).2⟩,hp'⟩

theorem charge_sum (J S : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (Z B : ℝ) :
    ∑ s ∈ S, charge J S θ Z B s =
    32 * B^2 * ((∑ i ∈ J, ∑ j ∈ J, ((relations S (θ i) (θ j) Z).card:ℝ)) * Z) := by
  rw [← relation_sum J S θ Z,sum_product_right]
  unfold charge
  rw [← mul_sum]
  ring

end HXEX19.Collision
end

/- Goldbach19.PrefixAbel -/
section
namespace HXEX19.Collision

open Finset

theorem prefix_abel (S : Finset ℕ) (f : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : AntitoneOn w (S : Set ℕ)) (hw0 : ∀ s ∈ S, 0 ≤ w s)
    (hw1 : ∀ s ∈ S, w s ≤ 1) :
    ∃ k : ℕ, ‖∑ s ∈ S, (w s:ℂ) * f s‖ ≤ ‖∑ s ∈ S with s < k, f s‖ := by
  
  have aux (T : Finset ℕ) (hT : T ⊆ S) (c : ℝ) (hc : ∀ s ∈ T, c ≤ w s) :
      ∃ k : ℕ, ‖∑ s ∈ T, ((w s - c : ℝ) : ℂ) * f s‖ ≤
        (1 - c) * ‖∑ s ∈ T with s < k, f s‖ := by
    induction T using Finset.induction_on_max generalizing c with
    | empty => exact ⟨0, by simp⟩
    | insert m T hlt ih =>
      have hm : m ∉ T := fun h => (hlt m h).false
      have hmS : m ∈ S := hT (mem_insert_self m T)
      have htS : T ⊆ S := (subset_insert m T).trans hT
      have hcm := sub_nonneg.mpr (hc m (mem_insert_self m T))
      have hm1 := sub_nonneg.mpr (hw1 m hmS)
      obtain ⟨k, hrest⟩ := ih htS (w m) (fun s hs => hw (htS hs) hmS (hlt s hs).le)
      
      have hp : (insert m T).filter (fun s => s < min k m) = T.filter (fun s => s < k) := by
        rw [filter_insert, ite_eq_right (not_lt_of_ge (min_le_right k m))]
        exact filter_congr fun s hs => by simp [lt_min_iff, hlt s hs]
      have hall : (insert m T).filter (fun s => s < m + 1) = insert m T := by
        apply filter_true_of_mem
        intro s hs
        rcases mem_insert.mp hs with rfl | hs
        · exact Nat.lt_succ_self _
        · exact (hlt s hs).trans (Nat.lt_succ_self m)
      obtain ⟨j, hfull, hpre⟩ : ∃ j : ℕ,
          ‖∑ s ∈ insert m T, f s‖ ≤ ‖∑ s ∈ insert m T with s < j, f s‖ ∧
          ‖∑ s ∈ T with s < k, f s‖ ≤ ‖∑ s ∈ insert m T with s < j, f s‖ := by
        rcases le_total ‖∑ s ∈ insert m T, f s‖ ‖∑ s ∈ T with s < k, f s‖ with h | h
        · exact ⟨min k m, by rw [hp]; exact ⟨h, le_rfl⟩⟩
        · exact ⟨m + 1, by rw [hall]; exact ⟨le_rfl, h⟩⟩
      have hsplit : (∑ s ∈ insert m T, ((w s - c : ℝ) : ℂ) * f s) =
          ((w m - c : ℝ) : ℂ) * (∑ s ∈ insert m T, f s) +
          ∑ s ∈ T, ((w s - w m : ℝ) : ℂ) * f s := by
        rw [sum_insert hm, sum_insert hm, mul_add, add_assoc, mul_sum, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun s _ => ?_
        rw [← add_mul, ← Complex.ofReal_add]
        ring_nf
      refine ⟨j, ?_⟩
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcm]
      refine (add_le_add (mul_le_mul_of_nonneg_left hfull hcm)
        (hrest.trans (mul_le_mul_of_nonneg_left hpre hm1))).trans ?_
      rw [← add_mul, sub_add_sub_cancel']
  simpa using aux S (Subset.refl S) 0 hw0

end HXEX19.Collision
end

/- Goldbach19.PrefixEnergy -/
section
namespace HXEX19.Collision

open Finset

private lemma prefix_norm_add {n : ℝ} (hn : 0 < n) (x y : ℂ) :
    n * ‖x + y‖^2 ≤ (n+1) * (n * ‖x‖^2 + ‖y‖^2) := by
  calc
    _ ≤ n * (‖x‖ + ‖y‖)^2 := by gcongr; exact norm_add_le x y
    _ ≤ _ := by linarith only [sq_nonneg (n * ‖x‖ - ‖y‖)]

private lemma prefix_step (E S : Finset ℕ) (f : ℕ → ℕ → ℂ) (k : ℕ → ℕ)
    (d : ℕ) {n : ℝ} (hn : 0 < n) :
    let L := S.filter (fun s => s < d)
    let R := S.filter (fun s => ¬ s < d)
    n * (∑ m ∈ E, ‖∑ s ∈ S with s < k m, f m s‖^2) ≤
      (n+1) * (n * (∑ m ∈ E, ‖∑ s ∈ L, f m s‖^2) +
        ((∑ m ∈ E, ‖∑ s ∈ L with s < k m, f m s‖^2) +
         (∑ m ∈ E, ‖∑ s ∈ R with s < k m, f m s‖^2))) := by
  intro L R
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have split_sum : (∑ s ∈ S with s < k m, f m s) =
      (∑ s ∈ L with s < k m, f m s) + (∑ s ∈ R with s < k m, f m s) := by
    rw [sum_filter (s := S), sum_filter (s := L), sum_filter (s := R)]
    exact (sum_filter_add_sum_filter_not S (fun s => s < d)
      (fun s => if s < k m then f m s else 0)).symm
  rw [split_sum]
  by_cases hcut : d < k m
  · have hL : L.filter (fun s => s < k m) = L :=
      filter_eq_self.mpr fun _ hs => lt_trans (mem_filter.mp hs).2 hcut
    rw [hL]
    refine (prefix_norm_add hn _ _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)
  · have hR : R.filter (fun s => s < k m) = ∅ := by
      refine filter_eq_empty_iff.mpr fun s hs hsk => ?_
      exact (mem_filter.mp hs).2 (lt_of_lt_of_le hsk (le_of_not_gt hcut))
    rw [hR, sum_empty, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity))
      (sq_nonneg _) (by positivity)

theorem prefix_energy (E S : Finset ℕ) (f : ℕ → ℕ → ℂ) (w : ℕ → ℝ) (k : ℕ → ℕ)
    {l b : ℕ} (hs : ∀ s ∈ S, l ≤ s ∧ s < l + 2^b)
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    (∑ m ∈ E, ‖∑ s ∈ S with s < k m, f m s‖^2) ≤
      ((b:ℝ)+1)^2 * ∑ s ∈ S, w s := by
  induction b generalizing S l with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul]
    refine le_trans ?_ (h S (Subset.refl _))
    refine sum_le_sum fun m _ => ?_
    by_cases hcut : l < k m
    · have hS : S.filter (fun s => s < k m) = S := by
        refine filter_eq_self.mpr fun s hmem => ?_
        have hbound := (hs s hmem).2
        rw [pow_zero] at hbound
        omega
      rw [hS]
    · have hS : S.filter (fun s => s < k m) = ∅ :=
        filter_eq_empty_iff.mpr fun s hmem hsk => hcut (lt_of_le_of_lt (hs s hmem).1 hsk)
      simp only [hS, sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  | succ b ih =>
    let d := l + 2^b
    let L := S.filter (fun s => s < d)
    let R := S.filter (fun s => ¬ s < d)
    have hLS : L ⊆ S := filter_subset _ _
    have hRS : R ⊆ S := filter_subset _ _
    have hL := ih (S := L) (l := l)
      (fun s hmem => ⟨(hs s (hLS hmem)).1, (mem_filter.mp hmem).2⟩)
      (fun s hmem => hw s (hLS hmem)) (fun T ht => h T (ht.trans hLS))
    have hR := ih (S := R) (l := d) (by
      intro s hmem
      refine ⟨le_of_not_gt (mem_filter.mp hmem).2, ?_⟩
      have hbound := (hs s (hRS hmem)).2
      rw [pow_succ] at hbound
      dsimp only [d]
      omega)
      (fun s hmem => hw s (hRS hmem)) (fun T ht => h T (ht.trans hRS))
    have hsum : (∑ s ∈ L, w s) + (∑ s ∈ R, w s) = ∑ s ∈ S, w s :=
      sum_filter_add_sum_filter_not S (fun s => s < d) w
    have hchild := add_le_add hL hR
    rw [← mul_add, hsum] at hchild
    have hfull := (h L hLS).trans
      (sum_le_sum_of_subset_of_nonneg hLS (fun s hmem _ => hw s hmem))
    let n := (b : ℝ) + 1
    have hn : 0 < n := by unfold n; positivity
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_right₀ hn).mp
    refine (prefix_step E S f k d hn).trans ?_
    calc
      _ ≤ (n+1) * (n * (∑ s ∈ S, w s) + n^2 * (∑ s ∈ S, w s)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hfull hn.le) hchild) (by positivity)
      _ = n * ((n+1)^2 * ∑ s ∈ S, w s) := by ring

end HXEX19.Collision
end

/- Goldbach19.WeightedPair -/
section
namespace HXEX19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def weighted (J S E : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ))
    (ρ a b : ℕ → ℂ) (w : ℕ → ℕ → ℝ) : ℂ :=
  ∑ m ∈ E, b m * ∑ s ∈ S, (w m s:ℂ) * phase J θ ρ a m s

variable {X L l d : ℕ} {Z B V P δ H : ℝ} {J E S : Finset ℕ} {ρ a : ℕ → ℂ}
  {t : AddCircle (1:ℝ)} {w : ℕ → ℕ → ℝ}

theorem weighted_energy (θ : ℕ → AddCircle (1:ℝ)) (b : ℕ → ℂ)
    (hz : 1 ≤ Z) (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) (hs : ∀ s ∈ S, l ≤ s ∧ s < l + 2^d)
    (hw : ∀ m, AntitoneOn (w m) (S : Set ℕ) ∧
      (∀ s ∈ S, 0 ≤ w m s) ∧ (∀ s ∈ S, w m s ≤ 1)) :
    ‖weighted J S E θ ρ a b w‖^2 ≤
      (∑ m ∈ E, ‖b m‖^2) * (((d:ℝ)+1)^2 * ∑ s ∈ S, charge J S θ Z B s) := by
  classical
  let f := phase J θ ρ a
  have hab (m : ℕ) := prefix_abel S (f m) (w m)
    (hw m).1 (hw m).2.1 (hw m).2.2
  choose k hk using hab
  have hp := zero_lt_one.trans_le hz
  have hE := prefix_energy E S f (charge J S θ Z B) k hs
    (fun _ _ => by unfold charge; positivity) (phase_energy θ hz hρ ha hm)
  let g (m : ℕ) := ∑ s ∈ S, (w m s:ℂ) * f m s
  unfold weighted
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq E (fun m => ‖b m‖) (fun m => ‖g m‖)).trans
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum (fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hk m) 2)).trans hE)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem weighted_sparse (b : ℕ → ℂ) (hx : 0 < X) (hv : 0 < V)
    (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hsmall : 16384*(H*L)^2 ≤ Z) (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ H)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) (hS : ∀ s ∈ S, l ≤ s ∧ s < l + 2^d)
    (hw : ∀ m, AntitoneOn (w m) (S : Set ℕ) ∧
      (∀ s ∈ S, 0 ≤ w m s) ∧ (∀ s ∈ S, w m s ≤ 1)) :
    ‖weighted J S E (fun i => t + sample X i) ρ a b w‖^2 ≤
      1048576 * (∑ m ∈ E, ‖b m‖^2) * (((d:ℝ)+1)*B)^2 *
        J.card * (H*L)^2 * rowCost X δ V H Z L := by
  have h := weighted_energy (fun i => t + sample X i) b hz hρ ha hm hS hw
  rw [charge_sum] at h
  have ht := all_relations hx hv hc hh hz hl hu hs
  rw [diagonal,ite_eq_left hsmall,mul_zero,zero_add] at ht
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 32*B^2)) (sq_nonneg ((d:ℝ)+1)))
    (show 0 ≤ ∑ m ∈ E, ‖b m‖^2 from sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
  ring

end HXEX19.Collision
end

/- Goldbach19.ExactRectangle -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

noncomputable def longSide (X W : ℕ) : Finset ℕ := Icc 1 (4*X / W)

theorem long_mem {W m : ℕ} (hw : 0 < W) (hm : m ∈ longSide X W) :
    0 < m ∧ m ≤ 4*X ∧ (m:ℝ) ≤ 4*(X:ℝ)/W := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  refine ⟨h1,h2.trans (Nat.div_le_self _ _),?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hw).mp h2

noncomputable def phaseAt (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (i : ℕ) :=
  direction (signal ψ X (t + sample X i))

theorem phaseAt_bound (i : ℕ) : ‖phaseAt ψ X t i‖ ≤ 1 := by
  unfold phaseAt
  by_cases h : signal ψ X (t + sample X i) = 0
  · simp [h,direction]
  exact (direction_unit h).le

theorem exact_rectangle (hψ : Cutoff ψ) (hx : 0 < X) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (s : Shape (4*X) j) (i : Part j) :
    let W := width s i
    evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s) =
      weighted J (Ico W (2*W)) (longSide X W) (fun k => t + sample X k)
        (phaseAt ψ X t) (fun k => (atom (4*X) j i k:ℂ))
        (fun m => (rest s i m:ℂ)) (smooth ψ X) := by
  let W := width s i
  let F := band (atom (4*X) j i) (level s i)
  let G := rest s i
  let w := testWeight ψ X t J
  have hw := width_pos s i
  have hz (n : ℕ) (h : 4*X ≤ n) : w n = 0 := by
    have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast h
    unfold w testWeight weights
    rw [ite_eq_right (show n ≠ 0 by omega)]
    rw [hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]
    simp
  have hF (k : ℕ) (h : F k ≠ 0) : W ≤ k ∧ k < 2*W :=
    ⟨(band_mem h).1,(band_mem h).2.1⟩
  let A (m : ℕ) := (G m:ℂ) * ∑ k ∈ Ico W (2*W), (F k:ℂ) * w (k*m)
  dsimp only
  rw [evaluate,split_piece s i]
  apply (rectangle (4*X) W hw F G w hz hF).trans
  have hsub : longSide X W ⊆ Icc 1 (4*X) := Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
  have htr : ∑ m ∈ Icc 1 (4*X), A m = ∑ m ∈ longSide X W, A m := by
    symm
    refine sum_subset hsub fun m hmiss h => ?_
    have hmw : 4*X < m*W := lt_of_not_ge fun h' =>
      h (mem_Icc.mpr ⟨(mem_Icc.mp hmiss).1,(Nat.le_div_iff_mul_le hw).mpr h'⟩)
    unfold A
    rw [sum_eq_zero,mul_zero]
    intro k hk
    have hk' := Nat.mul_le_mul_left m (mem_Ico.mp hk).1
    rw [hz _ (by rw [Nat.mul_comm k m]; exact hmw.le.trans hk'),mul_zero]
  apply htr.trans
  unfold weighted
  refine sum_congr rfl fun m hm => ?_
  unfold A
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkm := (Nat.mul_pos (hw.trans_le (mem_Ico.mp hk).1) (mem_Icc.mp hm).1).ne'
  unfold F w testWeight phase
  rw [band_value _ hk,weights,ite_eq_right hkm,Nat.cast_mul,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hphase : fourier ((k*m:ℕ):ℤ) (t + sample X a) =
      fourier (m:ℤ) (k • (t + sample X a)) := by
    rw [fourier_apply,fourier_apply,Nat.mul_comm k m,natCast_zsmul,natCast_zsmul,mul_smul]
  rw [hphase]
  unfold phaseAt smooth
  ring

end HXEX19.Boxes
end
