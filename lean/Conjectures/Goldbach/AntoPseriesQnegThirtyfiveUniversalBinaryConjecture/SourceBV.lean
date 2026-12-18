import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.BoxEdges
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.BoxLog
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.CoprimeLoss
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.TupleTransfer
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.RoughSieve

/-! Summed distribution for each ordered source channel. Only the exact
Euler probabilities and the unprojected tuple mass remain in the main term.
The box estimate is applied before dropping a product boundary. -/
open Finset Filter Real CMGold MaynardFiniteRay Mine41
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35
open Sieve
namespace Rect
variable {n X : ℕ} {F : Frame n} {d H : Idl} {B : ℝ}

def oscillation (X : ℕ) (F : Frame n) : ℝ :=
  spread X * F.points.card + (F.points.filter (edge X)).card

theorem osc_nn (h : Fine n X) (F : Frame n) : 0 ≤ oscillation X F :=
  (add_nonneg (mul_nonneg (spread_pos h.large).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

theorem cell_discrepancy (h : Fine n X) (hv : Valid F X) (ht : Thin F X)
    (hm : (F.shell X).Nonempty) (u : (O ⧸ d)ˣ) :
    |actual (F.shell X) u - expected (F.shell X) d| ≤
      rayError F.points logProduct idealProduct u + oscillation X F * density d := by
  have he := remove_log_weights h hv ht u
  rw [div_eq_mul_inv] at he
  rw [oscillation,add_mul,density,← add_assoc]
  by_cases hn : F.shell X = F.points
  · rw [hn]
    exact he.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (density_nn d)))
  rw [mixed h ht hm hn]
  have ha : actual (F.shell X) u ≤ actual F.points u :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset ..)))
  have hb : expected (F.shell X) d ≤ F.points.card / rayIndex d :=
    (expected_le ..).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..))
      (index_nn _))
  have hc := expected_le F.points d
  rw [div_eq_mul_inv] at hb hc
  have hp : 0 ≤ actual (F.shell X) u := Nat.cast_nonneg _
  have hq : 0 ≤ expected (F.shell X) d := div_nonneg (Nat.cast_nonneg _) (index_nn _)
  apply abs_le.mpr
  constructor
  · linarith only [hp,hb,le_trans (abs_nonneg _) he]
  linarith only [ha,hc,hq,(abs_le.mp he).2]

theorem osc_sum (h : Fine n X) (hv : Valid F X) :
    ∑ j ∈ F.active X, oscillation X (F.cell X j) ≤ 3 * area n * (X / (log X)^24) := by
  have hl := zero_lt_one.trans_le h.log_ge
  have hc := cover_mass h hv
  rw [Frame.cover,card_biUnion (cells_pairwise h.large F),Nat.cast_sum] at hc
  have hs : spread X ≤ 1/(log X)^24 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.log_ge (by decide))
  simp only [oscillation,sum_add_distrib,← mul_sum]
  have ha := area_pos n
  have he := mul_le_mul hs hc (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  exact (add_le_add he (edge_mass h hv)).trans_eq (by ring)

theorem partition_count (h : Fine n X) (hv : Valid F X) (P : (Fin n → Idl) → Prop) :
    (((F.shell X).filter P).card:ℝ) =
      ∑ j ∈ F.active X, ((((F.cell X j).shell X).filter P).card:ℝ) := by
  have hd : (↑(F.active X) : Set (Fin n → ℕ)).PairwiseDisjoint
      (fun j => ((F.cell X j).shell X).filter P) :=
    fun _ ha _ hb h' => (shell_pairwise h.large F ha hb h').mono (filter_subset ..) (filter_subset ..)
  rw [shell_eq hv h.large,filter_biUnion,card_biUnion hd,Nat.cast_sum]

theorem partition_discrepancy (h : Fine n X) (hv : Valid F X) (u : (O ⧸ d)ˣ) :
    |actual (F.shell X) u - expected (F.shell X) d| ≤
      (∑ j ∈ F.active X, rayError (F.cell X j).points logProduct idealProduct u) +
        (∑ j ∈ F.active X, oscillation X (F.cell X j)) * density d := by
  rw [actual,expected,partition_count h hv,partition_count h hv,sum_div,← sum_sub_distrib,
    sum_mul,← sum_add_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj =>
    cell_discrepancy h (hv.cell j) (thin_cell F X j) (mem_filter.mp hj).2 u)

def delta (X : ℕ) := (X:ℝ) / log X^16

theorem grid_absorb (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ F : Frame n, (F.active X).card * (X:ℝ)^(19999/20000:ℝ) ≤ delta X := by
  filter_upwards [fine n,ss_absorb (3^n) (51*n+16)
    (by norm_num : (19999/20000:ℝ) < 1)] with X h hu F
  rw [rpow_one,pow_add] at hu
  have hl := zero_lt_one.trans_le h.log_ge
  apply (mul_le_mul_of_nonneg_right (card_grid F h.log_ge) (by positivity :
    0 ≤ (X:ℝ)^(19999/20000:ℝ))).trans
  rw [delta,le_div_iff₀ (by positivity)]
  linarith only [hu]

theorem log_box_sum (hH : Fixed B H) (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ F : Frame n, Valid F X →
      ∀ u : (e : Finset Idl) → (O ⧸ (H * modulus e))ˣ,
      (∑ e ∈ level B X, ∑ j ∈ F.active X,
        rayError (F.cell X j).points logProduct idealProduct (u e)) ≤ delta X := by
  filter_upwards [fine n,grid_absorb n,fixed_modulus_bv hH.nonzero n 24,
    large_lower_endpoint] with X h hg hb hl F hv u
  rw [sum_comm]
  refine le_trans (b:=∑ _j ∈ F.active X, (X:ℝ)^(19999/20000:ℝ))
    (sum_le_sum fun j hj => ?_) (by rw [sum_const,nsmul_eq_mul];exact hg F)
  have hm := (mem_filter.mp hj).2
  let G := F.cell X j
  have hv' := hv.cell j
  refine hb G.cls G.lower G.upper hv'.principal (fun i => hl _ ?_) ?_
    (upper_prod h (thin_cell F X j) hm) _ (level_inj ..) (fun _ hd => level_mem_moduli h.large hd) u
  · rw [← cutoff_eq X h.large]
    exact Nat.floor_mono (exp_le_exp.mpr (hv'.lower i))
  intro i
  obtain ⟨x,hx⟩ := hm
  have hp := (mem_filter.mp hx).1
  exact Nat.floor_mono (exp_le_exp.mpr ((mem_points.mp hp i).2.2.1.le.trans
    (mem_points.mp hp i).2.2.2))

theorem coprime_bv (hH : Fixed B H) (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ F : Frame n, Valid F X →
      ∀ u : (e : Finset Idl) → (O ⧸ (H * modulus e))ˣ,
      (∑ e ∈ level B X,
        |actual (F.shell X) (u e) - expected (F.shell X) (H * modulus e)|) ≤
        (1 + 3 * area n * density H) * delta X := by
  filter_upwards [fine n,log_box_sum hH n] with X h hb F hv u
  apply (sum_le_sum (fun e _ => partition_discrepancy h hv (u e))).trans
  rw [sum_add_distrib,← mul_sum]
  have h₁ := zero_lt_one.trans_le h.log_ge
  have ho := sum_nonneg (s:=F.active X) (fun j _ => osc_nn h (F.cell X j))
  have hd := density_nn H
  refine (add_le_add (hb F hv u) (mul_le_mul (osc_sum h hv) (hH.sum h.log_ge)
    (sum_nonneg fun _ _ => density_nn _) (ho.trans (osc_sum h hv)))).trans_eq ?_
  unfold delta
  field_simp

theorem shell_card (h : Fine n X) (hv : Valid F X) : ((F.shell X).card:ℝ) ≤ area n * X := by
  apply le_trans _ (cover_mass h hv)
  rw [shell_eq hv h.large]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j,hj,(mem_filter.mp hx).1⟩

theorem missing_bv (hH : Fixed B H) (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ F : Frame n, Valid F X →
      (∑ e ∈ level B X, |expected (F.shell X) (H * modulus e) -
        (F.shell X).card * density (H * modulus e)|) ≤
        area n * n * density H * delta X := by
  filter_upwards [fine n,logScale_top.eventually (eventually_ge_atTop (B/3)),
    ss_absorb 2 24 (by norm_num : (0:ℝ) < 3/64)] with X h hb ha F hv
  have hc : B ≤ cutoff X := by unfold cutoff; linarith
  have hp (x : Fin n → Idl) (hx : x ∈ F.shell X) (i : Fin n) :
      Prime (x i) ∧ cutoff X < ell (x i) :=
    ⟨(mem_points.mp (mem_filter.mp hx).1 i).1,
      (hv.lower i).trans_lt (mem_points.mp (mem_filter.mp hx).1 i).2.2.1⟩
  have he (e : Finset Idl) : |expected (F.shell X) (H * modulus e) -
      (F.shell X).card * density (H * modulus e)| =
      (((F.shell X).card:ℝ) - ((F.shell X).filter
        (fun x => IsCoprime (idealProduct x) (H * modulus e))).card) * density (H * modulus e) := by
    rw [abs_sub_comm,abs_of_nonneg,sub_mul,expected,density,div_eq_mul_inv]
    · rfl
    exact sub_nonneg.mpr (expected_le ..)
  simp only [he]
  apply (hH.total_loss h.large h.log_ge hc (F.shell X) hp).trans
  have hl := zero_lt_one.trans_le h.log_ge
  have hx : (0:ℝ) < X := by exact_mod_cast (Nat.zero_lt_of_lt h.large)
  rw [rpow_zero,mul_one] at ha
  have hs : 2/(X:ℝ)^(3/64:ℝ) ≤ 1/log X^24 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact ha
  have hd := density_nn H
  apply (mul_le_mul_of_nonneg_right (shell_card h hv)
    (mul_nonneg (Nat.cast_nonneg n) (saving_nn H X))).trans
  unfold saving
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hd) (by positivity :
      0 ≤ log X^8)) (Nat.cast_nonneg n)) (mul_nonneg (area_pos n).le hx.le)) ?_
  unfold delta
  exact le_of_eq (by field_simp)

def constant (n : ℕ) (H : Idl) := 1 + 3 * area n * density H + area n * n * density H

theorem frame_bv (hH : Fixed B H) (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ F : Frame n, Valid F X →
      ∀ u : (e : Finset Idl) → (O ⧸ (H * modulus e))ˣ,
      (∑ e ∈ level B X, |actual (F.shell X) (u e) -
        (F.shell X).card * density (H * modulus e)|) ≤ constant n H * delta X := by
  filter_upwards [coprime_bv hH n,missing_bv hH n] with X hb hm F hv u
  apply (sum_le_sum (fun e _ => abs_sub_le _ (expected (F.shell X) (H * modulus e)) _)).trans
  rw [sum_add_distrib,constant,add_mul]
  exact add_le_add (hb F hv u) (hm F hv)

def wordFrame (X : ℕ) (a : List ℕ) : Frame a.length where
  cls i := digitClass (a.get i)
  lo i := Grid.left (Grid.forget (a.get i)) * logScale X
  hi i := Grid.right (Grid.forget (a.get i)) * logScale X

theorem valid_word {a : List ℕ} (hx : 1 < X) (hc : (a.map digitClass).prod = 1) :
    Valid (wordFrame X a) X := by
  have h := (logScale_pos hx).le
  constructor
  · have he := congrArg (List.map digitClass) (List.ofFn_get a)
    rw [List.map_ofFn] at he
    change (∏ i, (digitClass ∘ a.get) i) = 1
    rw [← List.prod_ofFn,he,hc]
  · exact fun i => mul_le_mul_of_nonneg_right
      (by exact_mod_cast (bin_bounds (Grid.forget (a.get i))).1) h
  intro i
  exact (mul_le_mul_of_nonneg_right
    (show (Grid.right (Grid.forget (a.get i)):ℝ) ≤ 65 by
      exact_mod_cast (bin_bounds _).2.1) h).trans (by unfold logScale at *; linarith)

theorem word_shell (X : ℕ) (a : List ℕ) :
    Tuple.shell X a = ((wordFrame X a).shell X).image List.ofFn := by
  rw [Tuple.shell,packet_box,filter_image]
  simp only [List.prod_ofFn]
  apply congrArg (Finset.image List.ofFn)
  ext x
  rw [mem_filter,Frame.shell,mem_filter]
  rfl

theorem word_actual (X : ℕ) (a : List ℕ) (u : (O ⧸ d)ˣ) :
    ((Tuple.rayShell X u a).card:ℝ) = actual ((wordFrame X a).shell X) u := by
  rw [Tuple.rayShell,word_shell,filter_image,card_image_of_injective _ List.ofFn_injective]
  simp only [List.prod_ofFn]
  rfl

theorem word_bv (hH : Fixed B H) {a : List ℕ} (hc : (a.map digitClass).prod = 1) :
    ∀ᶠ X : ℕ in atTop, ∀ u : (e : Finset Idl) → (O ⧸ (H * modulus e))ˣ,
      (∑ e ∈ level B X, |((Tuple.rayShell X (u e) a).card:ℝ) -
        (Tuple.shell X a).card * density (H * modulus e)|) ≤ constant a.length H * delta X := by
  filter_upwards [frame_bv hH a.length,eventually_gt_atTop 1] with X hb hx u
  simp only [word_actual,word_shell,card_image_of_injective _ List.ofFn_injective]
  exact hb _ (valid_word hx hc) u

end Rect

namespace Transfer
open Disc35.Tuple
variable {X b : ℕ} {B : ℝ} {H : Idl} {z : R} {r s : (O ⧸ H)ˣ}

theorem tower_nn (k : Channel) {f : List ℕ → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ tower k f :=
  sum_nonneg fun _ _ => div_nonneg
    (sum_nonneg fun a _ => mul_nonneg (score_nonneg ..) (hf a)) (Nat.cast_nonneg _)

theorem tower_difference (k : Channel) (f g : List ℕ → ℝ) :
    |tower k f - tower k g| ≤ tower k (fun a => |f a - g a|) := by
  unfold tower
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ => ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ Grid.stab p from Nat.cast_nonneg _),← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun a _ => ?_)) (Nat.cast_nonneg _)
  rw [← mul_sub,abs_mul,abs_of_nonneg (score_nonneg ..)]

theorem projected_bv (hH : Fixed B H) (k : Channel) :
    ∀ᶠ X : ℕ in atTop, ∀ u : (e : Finset Idl) → (O ⧸ (H * modulus e))ˣ,
    (∑ e ∈ level B X, |projected X k (u e) - raw X k * density (H * modulus e)|) ≤
      (X:ℝ) / (log X)^15 := by
  let C := tower k (fun a => Rect.constant a.length H)
  have ha : ∀ᶠ X : ℕ in atTop, ∀ p ∈ words, ∀ a ∈ allowed p,
      ∀ u : (e : Finset Idl) → (O ⧸ (H * modulus e))ˣ,
      (∑ e ∈ level B X, |((rayShell X (u e) a).card:ℝ) -
        (shell X a).card * density (H * modulus e)|) ≤ Rect.constant a.length H * Rect.delta X :=
    (eventually_all_finset _).mpr fun _ _ => (eventually_all_finset _).mpr
      fun _ h => Rect.word_bv hH (mem_filter.mp h).2
  filter_upwards [ha,eventually_gt_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop C)] with X ha hx hc u
  have hl := log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hd : 0 ≤ Rect.delta X := by unfold Rect.delta; positivity
  unfold projected raw
  simp only [tower_mul]
  refine le_trans (sum_le_sum fun e _ => tower_difference k _ _) ?_
  rw [tower_sum]
  apply le_trans (b:=C * Rect.delta X)
  · unfold C
    rw [tower_mul]
    exact tower_mono fun p hp a ha' => ha p hp a ha' u
  exact (mul_le_mul_of_nonneg_right (show C ≤ log X from hc) hd).trans_eq
    (by unfold Rect.delta; field_simp)

def region (X : ℕ) (r : (O ⧸ H)ˣ) := (annulus X).filter fun x => red H x = ↑r

def source (X : ℕ) (k : Channel) (r : (O ⧸ H)ˣ) : Weight R where
  points := region X r
  mass x := ordered X k (prin x)
  pos := fun _ _ => tower_nn k (fun _ => Nat.cast_nonneg _)

def mean (X : ℕ) (k : Channel) (H : Idl) := raw X k * density H

theorem mean_nn (X : ℕ) (k : Channel) (H : Idl) : 0 ≤ mean X k H :=
  mul_nonneg (tower_nn k (fun _ => Nat.cast_nonneg _)) (density_nn _)

theorem source_clean (hH : Fixed B H) (h : Admissible z b H r s) (X : ℕ) (k : Channel) :
    Clean B z (source X k r) := by
  intro x hx
  have he : red H (z-x) = ↑s := (h.reflect x).mpr (mem_filter.mp hx).2
  have hc := (unit_red H (z-x)).mp (by rw [he]; exact s.isUnit)
  have hu (p : Idl) (hp : Prime p) (hd : p ∣ H) : ¬ p ∣ prin (z-x) :=
    fun hf => hp.not_isUnit ((hc.of_isCoprime_of_dvd_left hf).isUnit_of_dvd hd)
  refine ⟨fun hn => hu ram ram_prime h.ram_dvd (by rw [hn];exact dvd_zero _),?_⟩
  exact fun p hp hd => lt_of_not_ge fun hl => hu p hp (hH.small p hp hl) hd

theorem source_projection (hH : Fixed B H) (h : Admissible z b H r s)
    (X : ℕ) (k : Channel) (e : Finset Idl) :
    ∃ u : (O ⧸ (H * modulus e))ˣ, e ∈ level B X →
      err (source X k r) (mark z) freq (mean X k H) e =
        |projected X k u - raw X k * density (H * modulus e)| := by
  by_cases hd : e ∈ level B X
  · have hp := level_primes hd
    obtain ⟨u,_,hu⟩ := divisibility_sum X k h hp.prod_ne (hH.coprime hd)
    refine ⟨u,fun _ => ?_⟩
    have he : (source X k r).measure (allHit (mark z) e) = projected X k u := by
      rw [← hu]
      simp only [Weight.measure,source,region,filter_filter]
      exact sum_congr (filter_congr fun x _ => and_congr_right fun _ => hp.prod_dvd.symm)
        (fun _ _ => rfl)
    rw [err,he,hH.density_mul hd,mean,mul_assoc]
    rfl
  exact ⟨1,fun he => False.elim (hd he)⟩

end Transfer
open Transfer

/-- All five nonnegative channels, uniformly for the chosen unit classes. -/
theorem source_bv {B : ℝ} {b : ℕ} {H : Idl} {z : R} {r s : (O ⧸ H)ˣ}
    (hH : Fixed B H) (h : Admissible z b H r s) (k : Channel) :
    ∀ᶠ X : ℕ in atTop, discrepancySum B z X (source X k r) (mean X k H) ≤
      (X:ℝ) / (log X)^15 := by
  filter_upwards [projected_bv hH k] with X hb
  choose u hu using source_projection hH h X k
  rw [discrepancySum,sum_congr rfl hu]
  exact hb u

end Disc35
end
