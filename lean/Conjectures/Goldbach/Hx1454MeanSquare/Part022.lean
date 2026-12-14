import Conjectures.Goldbach.Hx1454MeanSquare.Part015
import Conjectures.Goldbach.Hx1454MeanSquare.Part016
import Conjectures.Goldbach.Hx1454MeanSquare.Part021
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.SliceBlock -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

structure SliceBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j)
    (i l : Part j) (k : ℕ) (c : Bool × ℕ) : Prop where
  five : FiveBlock ψ X δ t J V P j s
  left : i ∈ bigAtoms s
  right : l ∈ bigAtoms s
  distinct : i ≠ l
  ordered : width s i ≤ width s l
  product : width s i * (width s l)^4 ≤ length s
  inside : 2*width s i ≤ 4*X
  start : 1 < (2:ℕ)^k
  below : ((2:ℕ)^k)^2 < width s i
  depth_bound : c.2 < depth (4*X)
  support : (slice (2^k) (atomBand (width s i)) c).Nonempty
  lower : (2:ℕ)^k ≤ 2^c.2
  upper : 2^c.2 ≤ width s i
  divides : 2^c.2 ∣ width s i
  size : length s ≤ (2^c.2*width s l)^4
  large : (J.card:ℝ)*V ≤ 2*(depth (4*X):ℝ)*loss (4*X)*‖slicePairing ψ X t J s i (2^k) c‖
  prime : 2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l →
    ∀ z ∈ slice (2^k) (atomBand (width s i)) c,
      z.2.2 = 1 ∧ shortPart z = z.2.1 ∧ z.2.1.Prime ∧
      longPart z = z.1 ∧ 0 < z.1 ∧ z.1 < 2^k ∧ 2^k < z.2.1

set_option maxRecDepth 4096 in
theorem select_five_slice (hψ : Cutoff ψ) (hx : 0 < X) (hy : 2^48 ≤ 4*(X:ℝ))
    (hb : FiveBlock ψ X δ t J V P j s) :
    ∃ i l k c, SliceBlock ψ X δ t J V P j s i l k c := by
  obtain ⟨i,hi,l,hl,hne,had,hsize,h2,k,hk,ha,hm,hscale⟩ := choose_prefix hx hy hb
  obtain ⟨c,hc,hs,hlarge⟩ := product_slice hψ hx hb.narrow.flat.product i hk ha h2
  obtain ⟨hlow,hup,hdvd⟩ := slice_width (a:=level s i) hk ha hs
  have hW := hm.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (width s l) hlow) 4)
  refine ⟨i,l,k,c,hb,hi,hl,hne,had,hsize,h2,hk,ha,hc,hs,hlow,hup,hdvd,hW,hlarge,?_⟩
  intro h z hz
  apply large_slice_prime (D:=width s l) hx hk ha hz _ h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hscale

end HXMS19.Boxes
end

/- Goldbach19.KeyEnergy -/
section
namespace HXMS19.Collision

open Finset

private lemma key_norm_add {n : ℝ} (hn : 0 < n) (x y : ℂ) :
    n * ‖x + y‖^2 ≤ (n+1) * (n * ‖x‖^2 + ‖y‖^2) := by
  calc
    _ ≤ n * (‖x‖ + ‖y‖)^2 := by gcongr; exact norm_add_le x y
    _ ≤ _ := by linarith only [sq_nonneg (n * ‖x‖ - ‖y‖)]

private lemma key_step {α β : Type} (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (q : α → ℕ) (k : β → ℕ)
    (d : ℕ) {n : ℝ} (hn : 0 < n) :
    let L := S.filter (fun s => q s < d)
    let R := S.filter (fun s => ¬ q s < d)
    n * (∑ m ∈ E, ‖∑ s ∈ S with q s < k m, f m s‖^2) ≤
      (n+1) * (n * (∑ m ∈ E, ‖∑ s ∈ L, f m s‖^2) +
        ((∑ m ∈ E, ‖∑ s ∈ L with q s < k m, f m s‖^2) +
         (∑ m ∈ E, ‖∑ s ∈ R with q s < k m, f m s‖^2))) := by
  intro L R
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have split_sum : (∑ s ∈ S with q s < k m, f m s) =
      (∑ s ∈ L with q s < k m, f m s) + (∑ s ∈ R with q s < k m, f m s) := by
    rw [sum_filter (s := S), sum_filter (s := L), sum_filter (s := R)]
    exact (sum_filter_add_sum_filter_not S (fun s => q s < d)
      (fun s => if q s < k m then f m s else 0)).symm
  rw [split_sum]
  by_cases hcut : d < k m
  · have hL : L.filter (fun s => q s < k m) = L :=
      filter_eq_self.mpr fun _ hs => lt_trans (mem_filter.mp hs).2 hcut
    rw [hL]
    refine (key_norm_add hn _ _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)
  · have hR : R.filter (fun s => q s < k m) = ∅ := by
      refine filter_eq_empty_iff.mpr fun s hs hsk => ?_
      exact (mem_filter.mp hs).2 (lt_of_lt_of_le hsk (le_of_not_gt hcut))
    rw [hR, sum_empty, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity))
      (sq_nonneg _) (by positivity)

private lemma key_energy_range {α β : Type} (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (w : α → ℝ) (q : α → ℕ) (k : β → ℕ)
    {l b : ℕ} (hs : ∀ s ∈ S, l ≤ q s ∧ q s < l + 2^b)
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    (∑ m ∈ E, ‖∑ s ∈ S with q s < k m, f m s‖^2) ≤
      ((b:ℝ)+1)^2 * ∑ s ∈ S, w s := by
  induction b generalizing S l with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul]
    refine le_trans ?_ (h S (Subset.refl _))
    refine sum_le_sum fun m _ => ?_
    by_cases hcut : l < k m
    · have hS : S.filter (fun s => q s < k m) = S := by
        refine filter_eq_self.mpr fun s hmem => ?_
        have hbound := (hs s hmem).2
        rw [pow_zero] at hbound
        omega
      rw [hS]
    · have hS : S.filter (fun s => q s < k m) = ∅ :=
        filter_eq_empty_iff.mpr fun s hmem hsk => hcut (lt_of_le_of_lt (hs s hmem).1 hsk)
      simp only [hS, sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  | succ b ih =>
    let d := l + 2^b
    let L := S.filter (fun s => q s < d)
    let R := S.filter (fun s => ¬ q s < d)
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
      sum_filter_add_sum_filter_not S (fun s => q s < d) w
    have hchild := add_le_add hL hR
    rw [← mul_add, hsum] at hchild
    have hfull := (h L hLS).trans
      (sum_le_sum_of_subset_of_nonneg hLS (fun s hmem _ => hw s hmem))
    let n := (b : ℝ) + 1
    have hn : 0 < n := by unfold n; positivity
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_right₀ hn).mp
    refine (key_step E S f q k d hn).trans ?_
    calc
      _ ≤ (n+1) * (n * (∑ s ∈ S, w s) + n^2 * (∑ s ∈ S, w s)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hfull hn.le) hchild) (by positivity)
      _ = n * ((n+1)^2 * ∑ s ∈ S, w s) := by ring

theorem key_energy {α β : Type} (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (w : α → ℝ) (q : α → ℕ) (k : β → ℕ)
    {b : ℕ} (hs : ∀ s ∈ S, q s < 2^b)
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    (∑ m ∈ E, ‖∑ s ∈ S with q s < k m, f m s‖^2) ≤
      ((b:ℝ)+1)^2 * ∑ s ∈ S, w s := by
  exact key_energy_range E S f w q k (l := 0) (b := b)
    (fun s hmem => ⟨Nat.zero_le _, by simpa using hs s hmem⟩) hw h

theorem key_energy_list {α β : Type} (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (w : α → ℝ) (cuts : List ((α → ℕ) × (β → ℕ)))
    {b : ℕ} (hs : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^b)
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s *
      (if cuts.all (fun c => decide (c.1 s < c.2 m)) then 1 else 0)‖^2) ≤
      ((b:ℝ)+1)^(2*cuts.length) * ∑ s ∈ T, w s := by
  induction cuts with
  | nil =>
    intro T hT
    simpa using h T hT
  | cons c cuts ih =>
    intro T hT
    let C := ((b:ℝ)+1)^(2*cuts.length)
    let g (m : β) (s : α) := f m s *
      (if cuts.all (fun a => decide (a.1 s < a.2 m)) then (1 : ℂ) else 0)
    have hprev := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    have hen : ∀ U ⊆ T, (∑ m ∈ E, ‖∑ s ∈ U, g m s‖^2) ≤ ∑ s ∈ U, C * w s := by
      intro U hU
      rw [← mul_sum]
      exact hprev U (hU.trans hT)
    have hC : 0 ≤ C := by unfold C; positivity
    have hc := key_energy E T g (fun s => C * w s) c.1 c.2 (b := b)
      (fun s hmem => hs c (List.mem_cons_self ..) s (hT hmem))
      (fun s hmem => mul_nonneg hC (hw s (hT hmem))) hen
    calc
      _ = ∑ m ∈ E, ‖∑ s ∈ T with c.1 s < c.2 m, g m s‖^2 := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_filter]
        congr 2
        refine sum_congr rfl fun s _ => ?_
        rw [List.all_cons]
        by_cases hcut : c.1 s < c.2 m
        · rw [decide_eq_true hcut, Bool.true_and]
          simp [g, hcut]
        · rw [decide_eq_false hcut, Bool.false_and]
          simp [hcut]
      _ ≤ ((b:ℝ)+1)^2 * ∑ s ∈ T, C * w s := hc
      _ = _ := by
        unfold C
        rw [← mul_sum, ← mul_assoc, ← pow_add, List.length_cons, Nat.mul_succ, add_comm 2]

end HXMS19.Collision
end

/- Goldbach19.RepeatedLabels -/
section
namespace HXMS19.Collision

open Finset

variable {α β : Type} [DecidableEq β] {E : Finset α} {S : Finset β}
  {q : α → β} {D : ℝ}

theorem sum_by_label (E : Finset α) (S : Finset β) (q : α → β)
    (hq : ∀ a ∈ E, q a ∈ S) {M : Type} [AddCommMonoid M] (g : α → M) :
    (∑ a ∈ E, g a) = ∑ b ∈ S, ∑ a ∈ E with q a = b, g a := by
  rw [sum_fiberwise_eq_sum_filter]
  exact (congrArg (fun U : Finset α => ∑ a ∈ U, g a) (filter_eq_self.mpr hq)).symm

theorem sum_repeated (f : β → ℝ) (hq : ∀ a ∈ E, q a ∈ S)
    (hm : ∀ b ∈ S, ((E.filter fun a => q a = b).card:ℝ) ≤ D)
    (hf : ∀ b ∈ S, 0 ≤ f b) :
    (∑ a ∈ E, f (q a)) ≤ D * ∑ b ∈ S, f b := by
  rw [sum_by_label E S q hq, mul_sum]
  refine sum_le_sum fun b hb => ?_
  calc
    _ = ∑ _a ∈ E with q _a = b, f b :=
      sum_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2
    _ = ((E.filter fun a => q a = b).card:ℝ) * f b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm b hb) (hf b hb)

theorem pair_repeated (f : β → β → ℝ) (hd : 0 ≤ D) (hq : ∀ a ∈ E, q a ∈ S)
    (hm : ∀ b ∈ S, ((E.filter fun a => q a = b).card:ℝ) ≤ D)
    (hf : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ f a b) :
    (∑ a ∈ E, ∑ b ∈ E, f (q a) (q b)) ≤ D^2 * ∑ a ∈ S, ∑ b ∈ S, f a b := by
  calc
    _ ≤ ∑ a ∈ E, D * ∑ b ∈ S, f (q a) b :=
      sum_le_sum fun a ha => sum_repeated (f (q a)) hq hm (hf _ (hq _ ha))
    _ = D * ∑ a ∈ E, ∑ b ∈ S, f (q a) b := by rw [mul_sum]
    _ ≤ _ := by
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (sum_repeated (fun a => ∑ b ∈ S, f a b) hq hm (fun a ha => sum_nonneg (hf a ha))) hd

end HXMS19.Collision
end

/- Goldbach19.LabelPrefix -/
section
namespace HXMS19.Collision

open Finset

variable {α β : Type}

private theorem sum_on_keys (S : Finset α) (q : α → ℕ) (g : α → ℂ)
    (v : ℕ → ℂ) :
    (∑ a ∈ S, v (q a) * g a) =
      ∑ b ∈ S.image q, v b * ∑ a ∈ S with q a = b, g a := by
  rw [sum_by_label S (S.image q) q (fun _ ha => mem_image_of_mem q ha)]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem key_abel (S : Finset α) (q : α → ℕ) (g : α → ℂ) (v : ℕ → ℝ)
    (hv : Antitone v) (h0 : ∀ n, 0 ≤ v n) (h1 : ∀ n, v n ≤ 1) :
    ∃ k : ℕ, ‖∑ a ∈ S, (v (q a):ℂ) * g a‖ ≤ ‖∑ a ∈ S with q a < k, g a‖ := by
  let F (b : ℕ) : ℂ := ∑ a ∈ S with q a = b, g a
  obtain ⟨k,hk⟩ := prefix_abel (S.image q) F v (hv.antitoneOn _)
    (fun n _ => h0 n) (fun n _ => h1 n)
  refine ⟨k,?_⟩
  rw [sum_on_keys S q g (fun n => (v n:ℂ))]
  have h := sum_on_keys S q g (fun n => if n < k then (1:ℂ) else 0)
  simp only [ite_mul,one_mul,zero_mul,← sum_filter] at h
  rw [h]
  exact hk

noncomputable def screened (f : β → α → ℂ)
    (cuts : List ((α → ℕ) × (β → ℕ))) (m : β) (s : α) : ℂ :=
  f m s * (if cuts.all (fun c => decide (c.1 s < c.2 m)) then 1 else 0)

theorem screened_energy (E : Finset β) (S : Finset α) (f : β → α → ℂ)
    (w : α → ℝ) (cuts : List ((α → ℕ) × (β → ℕ)))
    (q : α → ℕ) (v : β → ℕ → ℝ)
    {b : ℕ} (hs : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^b)
    (hq : ∀ s ∈ S, q s < 2^b)
    (hv : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1))
    (hw : ∀ s ∈ S, 0 ≤ w s)
    (h : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, f m s‖^2) ≤ ∑ s ∈ T, w s) :
    (∑ m ∈ E, ‖∑ s ∈ S, (v m (q s):ℂ) * screened f cuts m s‖^2) ≤
      ((b:ℝ)+1)^(2*(cuts.length+1)) * ∑ s ∈ S, w s := by
  choose k hk using (fun m => key_abel S q (screened f cuts m) (v m)
    (hv m).1 (hv m).2.1 (hv m).2.2)
  let D := ((b:ℝ)+1)^(2*cuts.length)
  have hd : 0 ≤ D := by unfold D; positivity
  have hu : ∀ T ⊆ S, (∑ m ∈ E, ‖∑ s ∈ T, screened f cuts m s‖^2) ≤ ∑ s ∈ T, D*w s := by
    intro T hT
    rw [← mul_sum]
    exact key_energy_list E S f w cuts hs hw h T hT
  have he := key_energy E S (screened f cuts) (fun s => D*w s) q k hq
    (fun s hs' => mul_nonneg hd (hw s hs')) hu
  apply (sum_le_sum (s := E) (fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hk m) 2)).trans
  rw [← mul_sum] at he
  apply he.trans_eq
  unfold D
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  ring

end HXMS19.Collision
end

/- Goldbach19.LabelSieve -/
section
namespace HXMS19.Collision

open AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {α β γ : Type} {Z A D : ℝ} {S : Finset α} {E : Finset β}

noncomputable def closePairs (S : Finset α) (x : α → AddCircle (1:ℝ)) (Z : ℝ) : ℝ :=
  ∑ s ∈ S, ((S.filter fun t => ‖x s - x t‖ ≤ 1/(8*Z)).card:ℝ)

noncomputable def labelledPhase (x : α → AddCircle (1:ℝ)) (a : α → ℂ) (f : β → ℕ)
    (m : β) (s : α) : ℂ := a s * fourier (f m:ℤ) (x s)

noncomputable def perLabel (S : Finset α) (x : α → AddCircle (1:ℝ)) (D Z A : ℝ)
    (s : α) : ℝ :=
  D * (32 * Z * A^2) * ((S.filter fun t => ‖x s - x t‖ ≤ 1/(8*Z)).card:ℝ)

theorem labelled_energy (x : α → AddCircle (1:ℝ)) (a : α → ℂ) (f : β → ℕ)
    (hz : 1 ≤ Z) (hd : 0 ≤ D)
    (hf : ∀ m ∈ E, (f m:ℝ) ≤ Z)
    (hD : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ A) (T : Finset α) (ht : T ⊆ S) :
    (∑ m ∈ E, ‖∑ s ∈ T, labelledPhase x a f m s‖^2) ≤
      ∑ s ∈ T, perLabel S x D Z A s := by
  have hM (n : ℕ) (hn : n ∈ E.image f) : (n:ℝ) ≤ Z := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact hf _ hm
  have h := large_sieve T x a (E.image f) hz (fun s h => ha s (ht h)) hM
  have hu := sum_repeated (fun n : ℕ => ‖∑ s ∈ T, a s * fourier (n:ℤ) (x s)‖^2)
    (fun _ hm => mem_image_of_mem f hm) hD (fun _ _ => sq_nonneg _)
  apply hu.trans
  apply (mul_le_mul_of_nonneg_left h hd).trans
  unfold perLabel
  rw [← mul_sum, ← mul_assoc]
  have hz' := zero_lt_one.trans_le hz
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card fun t ht' =>
    mem_filter.mpr ⟨ht (mem_filter.mp ht').1, (mem_filter.mp ht').2⟩

theorem label_sieve (x : α → AddCircle (1:ℝ)) (a : α → ℂ) (f : β → ℕ)
    (b : β → ℂ) (cuts : List ((α → ℕ) × (β → ℕ)))
    (q : α → ℕ) (v : β → ℕ → ℝ) {d : ℕ}
    (hz : 1 ≤ Z) (hd : 0 ≤ D)
    (hf : ∀ m ∈ E, (f m:ℝ) ≤ Z)
    (hD : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ A)
    (hs : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^d)
    (hq : ∀ s ∈ S, q s < 2^d)
    (hv : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1)) :
    ‖∑ m ∈ E, b m * ∑ s ∈ S, (v m (q s):ℂ) *
      screened (labelledPhase x a f) cuts m s‖^2 ≤
      (∑ m ∈ E, ‖b m‖^2) * (((d:ℝ)+1)^(2*(cuts.length+1)) *
        (D * (32 * Z * A^2) * closePairs S x Z)) := by
  have hz' := zero_lt_one.trans_le hz
  have he := screened_energy E S (labelledPhase x a f) (perLabel S x D Z A)
    cuts q v hs hq hv (fun _ _ => by unfold perLabel; positivity)
    (labelled_energy x a f hz hd hf hD ha)
  unfold perLabel at he
  rw [← mul_sum] at he
  let g (m : β) := ∑ s ∈ S, (v m (q s):ℂ) * screened (labelledPhase x a f) cuts m s
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq E (fun m => ‖b m‖) (fun m => ‖g m‖)).trans
  exact mul_le_mul_of_nonneg_left he (sum_nonneg fun _ _ => sq_nonneg _)

end HXMS19.Collision
end
