import Mathlib
import Conjectures.Erdos.P52.Part038
import Conjectures.Erdos.P52.Part039
import Conjectures.Erdos.P52.Part040

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace ArchimedeanLabels
noncomputable section
open Classical Finset
variable {Ω A : Type}

def ball (s : Finset Ω) (f : Ω → ℂ) (z : ℂ) (r : ℝ) : Finset Ω :=
  s.filter (fun i => ‖f i - z‖ ≤ r)

def First (s : Finset Ω) (f : Ω → ℂ) (cap : ℕ) (z : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ (ball s f z r).card ≤ cap ∧ cap < (ball s f z (2*r)).card

variable {s : Finset Ω} {f : Ω → ℂ} {cap : ℕ}
    {x t t' z y y' : ℂ} {r r' : ℝ}

set_option maxHeartbeats 4000000 in
lemma tri (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

set_option maxHeartbeats 4000000 in
lemma First.incompatible (h : First s f cap t r) (k : First s f cap t' r')
    (hc : ‖t-t'‖ ≤ r/4) : r/4 < r' := by
  by_contra! lo
  have sub : ball s f t' (2*r') ⊆ ball s f t r := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have u := tri (f i) t' t
    rw [norm_sub_rev t' t] at u
    exact mem_filter.mpr ⟨hi,by linarith [h.1]⟩
  exact (not_lt.mpr ((card_le_card sub).trans h.2.1)) k.2.2

def scale (j : ℤ) : ℝ := (2 : ℝ)^j

set_option maxHeartbeats 4000000 in
lemma scale_pos (j : ℤ) : 0 < scale j := by unfold scale; positivity

set_option maxHeartbeats 4000000 in
lemma scale_gap {i j : ℤ} (h : i+2 ≤ j) : scale i ≤ scale j / 4 := by
  have e : (2:ℝ)^(i+2) ≤ (2:ℝ)^j :=
    zpow_le_zpow_right₀ (by norm_num) h
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_ofNat] at e
  unfold scale
  linarith

set_option maxHeartbeats 4000000 in
lemma First.near_scale {i j : ℤ} (hi : First s f cap t (scale i))
    (hj : First s f cap t' (scale j))
    (ht : ‖t-x‖ ≤ scale i / 8) (ht' : ‖t'-x‖ ≤ scale j / 8) :
    i ≤ j+1 := by
  by_contra! e
  have q := scale_gap (show j+2 ≤ i by omega)
  have u := tri t x t'
  rw [norm_sub_rev x t'] at u
  exact (not_lt.mpr q) (hi.incompatible hj (by linarith [hi.1]))

def coord (r a : ℝ) : ℤ := ⌊4*a/r⌋

def label (j : ℤ) (t : ℂ) : ℤ × ℤ × ℤ :=
  (j,coord (scale j) t.re,coord (scale j) t.im)

def pairList (r a : ℝ) : Finset ℤ := {⌊4*a/r-1/2⌋,⌊4*a/r-1/2⌋+1}

set_option maxHeartbeats 4000000 in
lemma pairList_two (r a : ℝ) : (pairList r a).card ≤ 2 :=
  by simp [pairList]

set_option maxHeartbeats 4000000 in
lemma coord_mem {a b : ℝ} (hr : 0 < r) (h : |a-b| ≤ r/8) :
    coord r a ∈ pairList r b := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have lo : 4*b/r-1/2 ≤ 4*a/r := by field_simp;linarith
  have hi : 4*a/r ≤ 4*b/r-1/2+1 := by field_simp;linarith
  have k := Int.floor_mono hi
  rw [Int.floor_add_one] at k
  have m := Int.floor_mono lo
  simp only [coord,pairList,mem_insert,mem_singleton]
  omega

set_option maxHeartbeats 4000000 in
lemma coord_close {a b : ℝ} (hr : 0 < r) (h : coord r a = coord r b) :
    |a-b| ≤ r/4 := by
  unfold coord at h
  have ha := Int.floor_le (4*a/r)
  have hb := Int.lt_floor_add_one (4*a/r)
  rw [h] at ha hb
  have k := Int.floor_le (4*b/r)
  have l := Int.lt_floor_add_one (4*b/r)
  have p : 4*a/r ≤ 4*b/r + 1 := by linarith
  have q : 4*b/r ≤ 4*a/r + 1 := by linarith
  field_simp at p q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 4000000 in
lemma label_thin (j : ℤ) (h : First s f cap t (scale j)) :
    (s.filter (fun i => label j (f i) = label j t)).card ≤ cap := by
  refine le_trans (card_le_card ?_) h.2.1
  intro i hi
  obtain ⟨hi,eq⟩ := mem_filter.mp hi
  have m := Prod.mk.inj (Prod.mk.inj eq).2
  have q := Complex.norm_le_abs_re_add_abs_im (f i-t)
  rw [Complex.sub_re,Complex.sub_im] at q
  exact mem_filter.mpr ⟨hi,by linarith [coord_close h.1 m.1,coord_close h.1 m.2,h.1]⟩

def options (j : ℤ) (x : ℂ) : Finset (ℤ × ℤ × ℤ) :=
  {j} ×ˢ (pairList (scale j) x.re ×ˢ pairList (scale j) x.im)

set_option maxHeartbeats 4000000 in
lemma options_four (j : ℤ) (x : ℂ) : (options j x).card ≤ 4 := by
  rw [options,card_product,card_product,card_singleton,one_mul]
  exact Nat.mul_le_mul (pairList_two ..) (pairList_two ..)

set_option maxHeartbeats 4000000 in
lemma mem_options {j : ℤ} (h : ‖t-x‖ ≤ scale j / 8) :
    label j t ∈ options j x := by
  have u := (Complex.abs_re_le_norm (t-x)).trans h
  have v := (Complex.abs_im_le_norm (t-x)).trans h
  rw [Complex.sub_re] at u
  rw [Complex.sub_im] at v
  exact mem_product.mpr ⟨mem_singleton.mpr rfl,mem_product.mpr
    ⟨coord_mem (scale_pos _) u,coord_mem (scale_pos _) v⟩⟩

set_option maxHeartbeats 4000000 in
theorem eight_labels (candidates : Finset A) (point : A → ℂ) (j : A → ℤ)
    (h : ∀ i ∈ candidates, First s f cap (point i) (scale (j i)))
    (ha : ∀ i ∈ candidates, ‖point i-x‖ ≤ scale (j i) / 8) :
    (candidates.image (fun i => label (j i) (point i))).card ≤ 8 := by
  rcases eq_empty_or_nonempty candidates with e|hne
  · simp [e]
  obtain ⟨i,hi,m⟩ := candidates.exists_min_image j hne
  refine le_trans (card_le_card (t:=options (j i) x ∪ options (j i+1) x) ?_) ?_
  · intro a he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    have lo := m u hu
    have up := (h _ hu).near_scale (h _ hi) (ha _ hu) (ha _ hi)
    have k := mem_options (ha _ hu)
    have : j u = j i ∨ j u = j i+1 := by omega
    rcases this with e|e
    · exact mem_union_left _ (by rw [e] at k ⊢;exact k)
    · exact mem_union_right _ (by rw [e] at k ⊢;exact k)
  · exact (card_union_le ..).trans (Nat.add_le_add (options_four ..) (options_four ..))

 
set_option maxHeartbeats 4000000 in
theorem parent_selection (candidates : Finset A) (point : A → ℂ) (r : A → ℝ)
    (h : ∀ i ∈ candidates, First s f cap (point i) (r i)) :
    ∃ reps ⊆ candidates,
      (cap+1)*reps.card ≤ (reps.biUnion (fun i => ball s f (point i) (2*r i))).card ∧
      ∀ j ∈ candidates, ∃ i ∈ reps, ‖point j-point i‖ ≤ 4*r j := by
  let b := fun i => ball s f (point i) (2*r i)
  induction candidates using Finset.strongInductionOn with
  | _ c ih =>
    rcases eq_empty_or_nonempty c with hh|hn
    · exact ⟨∅,empty_subset _,by simp,by simp [hh]⟩
    obtain ⟨i,hi,m⟩ := c.exists_min_image r hn
    let rest := c.filter (fun j => Disjoint (b i) (b j))
    have a : cap+1 ≤ (b i).card := (h i hi).2.2
    have n : i ∉ rest := by
      intro k
      have e := disjoint_self.mp (mem_filter.mp k).2
      rw [show b i = ∅ from e,card_empty] at a
      omega
    have sub : rest ⊂ c := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩
      intro he
      exact n (he.symm ▸ hi)
    obtain ⟨reps,hs,hc,hcov⟩ := ih rest sub (fun j hj => h _ (sub.1 hj))
    refine ⟨insert i reps,insert_subset hi (hs.trans sub.1),?_,?_⟩
    · have di : Disjoint (b i) (reps.biUnion b) := by
        rw [disjoint_left]
        intro j hj hk
        obtain ⟨v,hv,hk⟩ := mem_biUnion.mp hk
        exact disjoint_left.mp (mem_filter.mp (hs hv)).2 hj hk
      change (cap+1)*(insert i reps).card ≤ ((insert i reps).biUnion b).card
      rw [biUnion_insert,card_union_of_disjoint di,card_insert_of_notMem (fun e => n (hs e))]
      change (cap+1)*reps.card ≤ (reps.biUnion b).card at hc
      rw [Nat.mul_add,Nat.mul_one,add_comm]
      exact Nat.add_le_add a hc
    · intro j hj
      by_cases q : Disjoint (b i) (b j)
      · obtain ⟨v,hv,d⟩ := hcov _ (mem_filter.mpr ⟨hj,q⟩)
        exact ⟨v,mem_insert_of_mem hv,d⟩
      obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp q
      have x : ‖f u - point i‖ ≤ 2*r i := (mem_filter.mp hu).2
      have y : ‖f u - point j‖ ≤ 2*r j := (mem_filter.mp hv).2
      have z := tri (point j) (f u) (point i)
      rw [norm_sub_rev (point j) (f u)] at z
      exact ⟨i,mem_insert_self ..,by linarith [m j hj]⟩

set_option maxHeartbeats 4000000 in
theorem parent_cover (candidates : Finset A) (point : A → ℂ) (r : A → ℝ)
    (h : ∀ i ∈ candidates, First s f cap (point i) (r i)) :
    ∃ reps ⊆ candidates, (cap+1)*reps.card ≤ s.card ∧
      ∀ j ∈ candidates, ∃ i ∈ reps, ‖point j-point i‖ ≤ 4*r j := by
  obtain ⟨reps,hs,hc,hcov⟩ := parent_selection _ _ _ h
  refine ⟨reps,hs,hc.trans (card_le_card ?_),hcov⟩
  intro v hv
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp hi).1

set_option maxHeartbeats 4000000 in
theorem first_exists (hc : cap < s.card)
    (hl : (s.filter (fun i => f i = t)).card ≤ cap) :
    ∃ j : ℤ, First s f cap t (scale j) := by
  let pool := s.filter (fun i => f i ≠ t)
  have sub : pool ⊆ s := filter_subset ..
  have ne : pool.Nonempty := by
    by_contra h
    have bad : s ⊆ s.filter (fun i => f i = t) := by
      intro i hi
      exact mem_filter.mpr ⟨hi,Classical.by_contradiction fun k =>
        h ⟨i,mem_filter.mpr ⟨hi,k⟩⟩⟩
    exact (not_lt.mpr ((card_le_card bad).trans hl)) hc
  have pos (i) (h : i ∈ pool) : 0 < ‖f i-t‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (mem_filter.mp h).2)
  obtain ⟨a,ha,ma⟩ := pool.exists_min_image (fun i => ‖f i-t‖) ne
  obtain ⟨b,hb,mb⟩ := pool.exists_max_image (fun i => ‖f i-t‖) ne
  obtain ⟨u,hu,_⟩ := exists_mem_Ioc_zpow (pos _ ha) (by norm_num : (1:ℝ) < 2)
  obtain ⟨v,_,hv⟩ := exists_mem_Ioc_zpow (pos _ hb) (by norm_num : (1:ℝ) < 2)
  let P : ℤ → Prop := fun j => (ball s f t (scale j)).card ≤ cap
  have pu : P u := by
    refine le_trans (card_le_card ?_) hl
    intro i hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    by_contra hne
    exact (not_lt.mpr ((ma i (mem_filter.mpr ⟨hi,hne⟩)).trans hx)) hu
  have bound (z : ℤ) (hz : P z) : z ≤ v := by
    by_contra! h
    have hpow : (2:ℝ)^(v+1) ≤ scale z :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have cover : s ⊆ ball s f t (scale z) := by
      intro i hi
      refine mem_filter.mpr ⟨hi,?_⟩
      by_cases e : f i = t
      · simpa [e] using (scale_pos z).le
      exact (mb _ (mem_filter.mpr ⟨hi,e⟩)).trans (hv.trans hpow)
    exact (not_lt.mpr ((card_le_card cover).trans hz)) hc
  obtain ⟨j,hj,q⟩ := Int.exists_greatest_of_bdd (P:=P) ⟨v,bound⟩ ⟨u,pu⟩
  refine ⟨j,scale_pos _,hj,?_⟩
  by_contra! hn
  have e : scale (j+1) = 2*scale j := by
    unfold scale
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]
  have h : P (j+1) := by unfold P;rw [e];exact hn
  have := q _ h
  omega

set_option maxHeartbeats 4000000 in
theorem product_estimate {S y₀ : ℂ} {a b : ℝ}
    (ht : t = z*(S-y)) (hy : ‖y-y₀‖ ≤ 4*b) (h : ‖z‖*b ≤ a/32) :
    ‖t-z*(S-y₀)‖ ≤ a/8 := by
  rw [ht,show z*(S-y)-z*(S-y₀) = z*(y₀-y) by ring,norm_mul,norm_sub_rev y₀ y]
  linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg z)]

set_option maxHeartbeats 4000000 in
theorem summand_estimate {S t₀ : ℂ} {a b : ℝ}
    (hy : y = S-t/z) (ht : ‖t-t₀‖ ≤ 4*a) (hz : z ≠ 0)
    (h : 32*a ≤ ‖z‖*b) :
    ‖y-(S-t₀/z)‖ ≤ b/8 := by
  rw [hy,show (S-t/z)-(S-t₀/z) = (t₀-t)/z by ring,norm_div,norm_sub_rev t₀ t]
  exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr (by linarith)

def closeRatio (z a b : ℂ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ 1/2 ≤ ‖z / (a/b)‖ ∧ ‖z / (a/b)‖ ≤ 2

set_option maxHeartbeats 4000000 in
theorem close_of_errors {a b d : ℂ} (hd : 0 < ‖d‖)
    (ha : ‖d-a‖ ≤ ‖d‖/4) (hb : ‖d-z*b‖ ≤ ‖d‖/4) :
    closeRatio z a b := by
  have h0 := abs_le.mp ((abs_norm_sub_norm_le d a).trans ha)
  have h1 := abs_le.mp ((abs_norm_sub_norm_le d (z*b)).trans hb)
  have na : 0 < ‖a‖ := by linarith
  have nb : z*b ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨norm_pos_iff.mp na,right_ne_zero_of_mul nb,?_⟩
  rw [div_div_eq_mul_div,norm_div]
  exact ⟨(le_div_iff₀ na).mpr (by linarith),(div_le_iff₀ na).mpr (by linarith)⟩

set_option maxHeartbeats 4000000 in
lemma diff_error {a b a₀ b₀ : ℂ} {c : ℝ}
    (ha : ‖a-a₀‖ ≤ c) (hb : ‖b-b₀‖ ≤ c) :
    ‖(a-b)-(a₀-b₀)‖ ≤ 2*c := by
  rw [show (a-b)-(a₀-b₀) = (a-a₀)-(b-b₀) by ring]
  linarith [norm_sub_le_of_le ha hb]

 
set_option maxHeartbeats 4000000 in
theorem far_forces_ratio {t₀ t₀' y₀ y₀' : ℂ} {r₁ r₃ : ℝ}
    (hpos : 0 < r₁) (hgap : (2:ℝ)^32*r₃ ≤ r₁)
    (hrel : t-t' = z*(y'-y))
    (ht : ‖t-t₀‖ ≤ 4*r₃) (ht' : ‖t'-t₀'‖ ≤ 4*r₃)
    (hy : ‖z*y-z*y₀‖ ≤ 2048*r₃) (hy' : ‖z*y'-z*y₀'‖ ≤ 2048*r₃)
    (hfar : r₁/16 ≤ ‖t-t'‖) :
    closeRatio z (t₀-t₀') (y₀'-y₀) := by
  have hd : 0 < ‖t-t'‖ := by linarith
  apply close_of_errors hd
  · linarith [diff_error ht ht']
  · rw [hrel,mul_sub,mul_sub]
    rw [mul_sub] at hrel
    have e := diff_error hy' hy
    rw [hrel] at hfar
    linarith

set_option maxHeartbeats 4000000 in
lemma dyadic_half {i j : ℤ} (h : scale i/4 < scale j) : scale i/2 ≤ scale j := by
  have hj : i ≤ j+1 := by
    by_contra! k
    exact (not_lt.mpr (scale_gap (show j+2 ≤ i by omega))) h
  have he : scale i ≤ (2:ℝ)^(j+1) := zpow_le_zpow_right₀ (by norm_num) hj
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at he
  unfold scale at he ⊢
  linarith

set_option maxHeartbeats 4000000 in
lemma representative_error {y₀ : ℂ} {r₃ r₄ : ℝ}
    (hy : ‖y-y₀‖ ≤ 4*r₄) (h : ‖z‖*r₄ ≤ 512*r₃) :
    ‖z*y-z*y₀‖ ≤ 2048*r₃ := by
  rw [← mul_sub,norm_mul]
  linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg z)]

 
set_option maxHeartbeats 4000000 in
theorem exceptional_eight (c : Finset A) (T Y T₀ Y₀ : A → ℂ) (S z : ℂ)
    (j : A → ℤ) (r₃ : A → ℝ)
    (hr : ∀ i ∈ c, T i = z*(S-Y i))
    (hf : ∀ i ∈ c, First s f cap (T i) (scale (j i)))
    (hg : ∀ i ∈ c, (2:ℝ)^32*r₃ i ≤ scale (j i))
    (ht : ∀ i ∈ c, ‖T i-T₀ i‖ ≤ 4*r₃ i)
    (hy : ∀ i ∈ c, ‖z*Y i-z*Y₀ i‖ ≤ 2048*r₃ i)
    (hn : ∀ i ∈ c, ∀ k ∈ c, ¬closeRatio z (T₀ i-T₀ k) (Y₀ k-Y₀ i)) :
    (c.image (fun i => label (j i) (T i))).card ≤ 8 := by
  rcases eq_empty_or_nonempty c with e|hne
  · simp [e]
  obtain ⟨i,hi,mi⟩ := c.exists_max_image r₃ hne
  refine eight_labels (x:=T i) _ _ _ hf ?_
  intro k hk
  have rel : T i-T k = z*(Y k-Y i) := by rw [hr i hi,hr k hk]; ring
  have near : ‖T i-T k‖ < scale (j i)/16 := by
    by_contra! w
    exact hn _ hi _ hk (far_forces_ratio (scale_pos _) (hg _ hi) rel (ht _ hi)
      (by linarith [ht k hk,mi k hk]) (hy _ hi) (by linarith [hy k hk,mi k hk]) w)
  have size := dyadic_half ((hf i hi).incompatible (hf k hk) (by linarith [scale_pos (j i)]))
  rw [norm_sub_rev]
  linarith

end
end ArchimedeanLabels
end

section
namespace InfiniteScales
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open ArchimedeanLabels RectanglePartitions ComparisonEngine
variable {I J F : Type} [Field F] {r a : Finset I} {b l : Finset J}
variable {x z : I → F} {y : J → F} {K : ℕ → ℕ} {m j n : ℕ} {e c : ℝ}
variable {σ : F →+* ℂ} {α : I → ℕ → ℤ} {β : J → ℕ → ℤ} {f : I → F}

def radAt (j : ℤ) := scale (-j)

def index (z : ℂ) : ℤ :=
  if h : 0 < ‖z‖ then -(exists_mem_Ioc_zpow h (show (1:ℝ) < 2 by norm_num)).choose else 0

set_option maxHeartbeats 4000000 in
lemma rad_pos (j : ℤ) : 0 < radAt j := scale_pos _

set_option maxHeartbeats 4000000 in
lemma rad_anti {i j : ℤ} (h : i ≤ j) : radAt j ≤ radAt i :=
  zpow_le_zpow_right₀ (by norm_num) (neg_le_neg h)

set_option maxHeartbeats 4000000 in
lemma rad_add (i j : ℤ) : radAt (i+j) = radAt i * radAt j := by
  unfold radAt scale
  rw [neg_add,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]

set_option maxHeartbeats 4000000 in
lemma rad_times (i : ℤ) (n : ℕ) :
    radAt (i-n) = (2:ℝ)^n * radAt i := by
  rw [sub_eq_add_neg,rad_add,mul_comm]
  simp [radAt,scale]

set_option maxHeartbeats 4000000 in
lemma index_range {z : ℂ} (hz : z ≠ 0) :
    radAt (index z) < ‖z‖ ∧ ‖z‖ ≤ 2 * radAt (index z) := by
  have h := norm_pos_iff.mpr hz
  let hq := exists_mem_Ioc_zpow h (show (1:ℝ) < 2 by norm_num)
  have q : (2:ℝ)^hq.choose < ‖z‖ ∧ ‖z‖ ≤ (2:ℝ)^(hq.choose+1) := hq.choose_spec
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm _ (2:ℝ)] at q
  simpa only [index,dite_eq_left h,radAt,scale,neg_neg] using q

set_option maxHeartbeats 4000000 in
lemma index_ratio {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : index z = index w) :
    1/2 ≤ ‖z/w‖ ∧ ‖z/w‖ ≤ 2 := by
  have h1 := index_range hz
  have h2 := index_range hw
  rw [h] at h1
  rw [norm_div]
  exact ⟨(le_div_iff₀ (norm_pos_iff.mpr hw)).mpr (by linarith),
    (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr (by linarith)⟩

set_option maxHeartbeats 4000000 in
lemma radius_left {z : ℂ} {a b : ℤ} (hz : z ≠ 0) (h : a + 8 < b + index z) :
    ‖z‖ * radAt b ≤ radAt a / 32 := by
  have hq := rad_anti (show a + 6 ≤ index z + b by omega)
  rw [rad_add,rad_add] at hq
  have he : radAt 6 = 1/64 := by norm_num [radAt,scale]
  rw [he] at hq
  linarith [mul_le_mul_of_nonneg_right (index_range hz).2 (rad_pos b).le]

set_option maxHeartbeats 4000000 in
lemma radius_right {z : ℂ} {a b : ℤ} (hz : z ≠ 0) (h : b + index z + 8 < a) :
    32 * radAt a ≤ ‖z‖ * radAt b := by
  have hq := rad_anti (show (index z + b) + 5 ≤ a by omega)
  rw [rad_add,rad_add] at hq
  have he : radAt 5 = 1/32 := by norm_num [radAt,scale]
  rw [he] at hq
  linarith [mul_le_mul_of_nonneg_right (index_range hz).1.le (rad_pos b).le]

set_option maxHeartbeats 4000000 in
lemma radius_wide {z : ℂ} {a b : ℤ} (hz : z ≠ 0) (h : a ≤ b + index z + 8) :
    ‖z‖ * radAt b ≤ 512 * radAt a := by
  have hq := rad_anti (show a - (8:ℕ) ≤ index z + b by omega)
  rw [rad_add,rad_times] at hq
  linarith [mul_le_mul_of_nonneg_right (index_range hz).2 (rad_pos b).le]

structure Chart (σ : F →+* ℂ) (r : Finset I) (f : I → F) (K : ℕ → ℕ) (m : ℕ)
    (α : I → ℕ → ℤ) : Prop where
  scale_at : ∀ j ≤ m, ∀ i ∈ light r f (K m),
    First r (fun u => σ (f u)) (r.card/K j) (σ (f i)) (radAt (α i j))
  same : ∀ i i', f i = f i' → α i = α i'

set_option maxHeartbeats 4000000 in
lemma make_chart (σ : F →+* ℂ) (hr : r.Nonempty) (f : I → F)
    (hK : StrictMono K) (h2 : 2 ≤ K 0) (m : ℕ) :
    ∃ α : I → ℕ → ℤ, Chart σ r f K m α := by
  have h : ∀ t j, ∃ u : ℤ, j ≤ m → (∃ i ∈ light r f (K m), f i = t) →
      First r (fun i => σ (f i)) (r.card/K j) (σ t) (radAt u) := by
    intro t j
    by_cases hh : j ≤ m ∧ (∃ i ∈ light r f (K m), f i = t)
    · obtain ⟨hj,i,hi,rfl⟩ := hh
      have hk : 1 < K j := h2.trans (hK.monotone (Nat.zero_le _))
      have hl : (r.filter fun i' => σ (f i') = σ (f i)).card ≤ r.card/K j := by
        apply le_trans _ (light_at (hK.monotone hj) hi (by omega))
        apply card_le_card
        intro k hh
        obtain ⟨h1,h2⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨h1,σ.injective h2⟩
      obtain ⟨u,hu⟩ := first_exists (s := r) (f := fun i => σ (f i)) (t := σ (f i))
        (Nat.div_lt_self (card_pos.mpr hr) hk) hl
      exact ⟨-u,fun _ _ => by simpa only [radAt,neg_neg] using hu⟩
    · exact ⟨0,fun h1 h2 => (hh ⟨h1,h2⟩).elim⟩
  choose g hg using h
  exact ⟨fun i => g (f i),fun j hj i hi => hg _ _ hj ⟨i,hi,rfl⟩,
    fun i i' he => congrArg g he⟩

def tag (σ : F →+* ℂ) (f : I → F) (α : I → ℕ → ℤ) (j : ℕ) (i : I) :=
  label (-(α i j)) (σ (f i))

set_option maxHeartbeats 4000000 in
lemma Chart.det_tag (h : Chart σ r f K m α) (a : Finset I) (j : ℕ) :
    det a f (tag σ f α j) := by
  intro i _ i' _ he
  unfold tag
  rw [h.same i i' he,he]

set_option maxHeartbeats 4000000 in
lemma Chart.thin (h : Chart σ r f K m α) (hj : j ≤ m)
    (ha : a ⊆ light r f (K m)) : Thin r a (tag σ f α j) (K j) := by
  intro i hi
  apply le_trans _ (label_thin (-(α i j)) (h.scale_at j hj i (ha hi)))
  apply card_le_card
  intro k hk
  obtain ⟨hk,he⟩ := cell_iff.mp hk
  have hj' : -(α k j) = -(α i j) := (Prod.mk.inj he).1
  apply mem_filter.mpr
  refine ⟨light_sub _ _ _ (ha hk),?_⟩
  unfold tag at he
  rw [hj'] at he
  exact he

set_option maxHeartbeats 4000000 in
lemma Chart.representatives (h : Chart σ r f K m α) (hj : j ≤ m)
    (hk : 0 < K j) :
    ∃ g : I → ℂ, ((light r f (K m)).image g).card ≤ K j ∧
      ∀ i ∈ light r f (K m), ‖σ (f i) - g i‖ ≤ 4 * radAt (α i j) := by
  obtain ⟨R,_,hR,hh⟩ := parent_cover (light r f (K m)) (fun i => σ (f i))
    (fun i => radAt (α i j)) (h.scale_at j hj)
  rw [mul_comm] at hR
  have hp : ∀ i, ∃ g : ℂ, i ∈ light r f (K m) →
      g ∈ R.image (fun k => σ (f k)) ∧ ‖σ (f i) - g‖ ≤ 4 * radAt (α i j) := by
    intro i
    by_cases hi : i ∈ light r f (K m)
    · obtain ⟨k,hk,he⟩ := hh i hi
      exact ⟨σ (f k),fun _ => ⟨mem_image_of_mem _ hk,he⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose g hg using hp
  exact ⟨g,(card_le_card (image_subset_iff.mpr (fun i hi => (hg i hi).1))).trans
    (card_image_le.trans (heavy_cap hk hR)),fun i hi => (hg i hi).2⟩

set_option maxHeartbeats 4000000 in
lemma mul_id (σ : F →+* ℂ) (x z : I → F) (y : J → F) (i : I) (k : J) :
    σ (T x z i) = σ (z i) * (σ (x i + y k) - σ (y k)) := by simp [T,mul_comm]

set_option maxHeartbeats 4000000 in
lemma div_id (σ : F →+* ℂ) (x z : I → F) (y : J → F) (i : I) (k : J) (hz : z i ≠ 0) :
    σ (y k) = σ (x i + y k) - σ (T x z i) / σ (z i) := by
  have hn := (map_ne_zero σ).mpr hz
  rw [mul_id σ x z y i k,mul_div_cancel_left₀ _ hn]
  ring

set_option maxHeartbeats 4000000 in
lemma left_count (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m)) (hl : l ⊆ light b y (K m))
    (hα : Chart σ r (T x z) K m α) (hj : j < m)
    (g : J → ℂ) (hg : ∀ k ∈ light b y (K m), ‖σ (y k)-g k‖ ≤ 4*radAt (β k j))
    (hbad : ∀ i ∈ a, ∀ k ∈ l, α i (j+1) + 8 < β k j + index (σ (z i))) :
    ∀ w ∈ a ×ˢ l, ((blocks (a ×ˢ l) (pair (addObs x z y) (col g)) w).image
      (row (tag σ (T x z) α (j+1)))).card ≤ 16 := by
  intro w _
  let C := blocks (a ×ˢ l) (pair (addObs x z y) (col g)) w
  have sub : ∀ i ∈ C, i.1 ∈ a ∧ i.2 ∈ l := fun _ hi => mem_product.mp (cell_iff.mp hi).1
  apply le_trans _ (by decide : 8 ≤ 16)
  apply eight_labels (s := r) (f := fun i => σ (T x z i)) (cap := r.card/K (j+1))
    (x := σ (z w.1) * (σ (x w.1 + y w.2) - g w.2)) C
    (fun i => σ (T x z i.1)) (fun i => -(α i.1 (j+1)))
  · exact fun i hi => hα.scale_at _ hj i.1 (ha (sub i hi).1)
  · intro i hi
    have he := (cell_iff.mp hi).2
    have ht : g i.2 = g w.2 := (Prod.mk.inj he).2
    have hs : x i.1 + y i.2 = x w.1 + y w.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
    have hz : z i.1 = z w.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
    have hn := (map_ne_zero σ).mpr (h.nz i.1 (light_sub _ _ _ (ha (sub i hi).1)))
    rw [← ht,← hs,← hz]
    exact product_estimate (mul_id σ x z y i.1 i.2) (hg i.2 (hl (sub i hi).2))
      (radius_left hn (hbad _ (sub i hi).1 _ (sub i hi).2))

set_option maxHeartbeats 4000000 in
lemma right_count (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m)) (hl : l ⊆ light b y (K m))
    (hβ : Chart σ b y K m β) (hj : j < m)
    (g : I → ℂ) (hg : ∀ i ∈ light r (T x z) (K m),
      ‖σ (T x z i) - g i‖ ≤ 4*radAt (α i j))
    (hbad : ∀ i ∈ a, ∀ k ∈ l, β k (j+1) + index (σ (z i)) + 8 < α i j) :
    ∀ w ∈ a ×ˢ l, ((blocks (a ×ˢ l) (pair (addObs x z y) (row g)) w).image
      (col (tag σ y β (j+1)))).card ≤ 16 := by
  intro w _
  let C := blocks (a ×ˢ l) (pair (addObs x z y) (row g)) w
  have sub : ∀ i ∈ C, i.1 ∈ a ∧ i.2 ∈ l := fun _ hi => mem_product.mp (cell_iff.mp hi).1
  apply le_trans _ (by decide : 8 ≤ 16)
  apply eight_labels (s := b) (f := fun k => σ (y k)) (cap := b.card/K (j+1))
    (x := σ (x w.1 + y w.2) - g w.1 / σ (z w.1)) C
    (fun i => σ (y i.2)) (fun i => -(β i.2 (j+1)))
  · exact fun i hi => hβ.scale_at _ hj i.2 (hl (sub i hi).2)
  · intro i hi
    have he := (cell_iff.mp hi).2
    have ht : g i.1 = g w.1 := (Prod.mk.inj he).2
    have hs : x i.1 + y i.2 = x w.1 + y w.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
    have hz : z i.1 = z w.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
    have hv := h.nz i.1 (light_sub _ _ _ (ha (sub i hi).1))
    have hn := (map_ne_zero σ).mpr hv
    rw [← ht,← hs,← hz]
    exact summand_estimate (div_id σ x z y i.1 i.2 hv) (hg i.1 (ha (sub i hi).1))
      hn (radius_right hn (hbad _ (sub i hi).1 _ (sub i hi).2))

set_option maxHeartbeats 4000000 in
lemma no_mismatch (h : Context r b x z y e c K m)
    (hα : Chart σ r (T x z) K m α) (hβ : Chart σ b y K m β) :
    NoMismatch r b x z y K m c α β (fun i => index (σ (z i))) 8 := by
  intro j hj a ha l hl ht
  have ha' := ha.trans (light_sub ..)
  have hl' := hl.trans (light_sub ..)
  constructor
  · intro bad
    obtain ⟨g,hg,he⟩ := hβ.representatives hj.le (h.pos j)
    apply cut_row h ha' hl' ht (hα.thin hj ha) (hα.det_tag a _)
    have hs := (card_le_card (image_mono g hl)).trans hg
    have hinfo := info_by_hint (col_hint hs a) (left_count h ha hl hα hj g he bad)
      (h.pos j) (by decide)
    norm_num only [Nat.cast_ofNat] at hinfo
    exact hinfo
  · intro bad
    obtain ⟨g,hg,he⟩ := hα.representatives hj.le (h.pos j)
    apply cut_col h ha' hl' ht (hβ.thin hj hl) (hβ.det_tag l _)
    have hs := (card_le_card (image_mono g ha)).trans hg
    have hinfo := info_by_hint (row_hint hs l) (right_count h ha hl hβ hj g he bad)
      (h.pos j) (by decide)
    norm_num only [Nat.cast_ofNat] at hinfo
    exact hinfo

def offsets : Finset ℤ := Icc (-2) 2

def around (R V : Finset ℂ) : Finset ℤ :=
  ((((R ×ˢ R) ×ˢ (V ×ˢ V)) ×ˢ offsets).image fun p =>
    index ((p.1.1.1 - p.1.1.2) / (p.1.2.1 - p.1.2.2)) + p.2)

set_option maxHeartbeats 4000000 in
lemma around_size (R V : Finset ℂ) :
    (around R V).card ≤ R.card^2 * V.card^2 * 5 := by
  apply le_trans card_image_le
  simp only [card_product,sq,show offsets.card = 5 by decide,le_refl]

set_option maxHeartbeats 4000000 in
lemma scale_close {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : ‖z‖ ≤ 2 * ‖w‖) :
    index w ≤ index z + 2 := by
  by_contra! he
  have hgap := scale_gap (show -index w + 2 ≤ -index z by omega)
  change radAt (index w) ≤ radAt (index z) / 4 at hgap
  linarith [(index_range hz).1,(index_range hw).2]

set_option maxHeartbeats 4000000 in
lemma around_mem {R V : Finset ℂ} {z t t' u u' : ℂ} (hz : z ≠ 0)
    (ht : t ∈ R) (ht' : t' ∈ R) (hu : u ∈ V) (hu' : u' ∈ V)
    (h : closeRatio z (t-t') (u'-u)) : index z ∈ around R V := by
  let w := (t-t')/(u'-u)
  have hw : w ≠ 0 := div_ne_zero h.1 h.2.1
  have hr : 1/2 ≤ ‖z/w‖ ∧ ‖z/w‖ ≤ 2 := h.2.2
  rw [norm_div] at hr
  have h1 := scale_close hz hw ((div_le_iff₀ (norm_pos_iff.mpr hw)).mp hr.2)
  have h2 : index z ≤ index w + 2 := scale_close hw hz
    (by linarith [(le_div_iff₀ (norm_pos_iff.mpr hw)).mp hr.1])
  exact mem_image.mpr ⟨(((t,t'),(u',u)),index z-index w),
    mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ht,ht'⟩,mem_product.mpr ⟨hu',hu⟩⟩,
      mem_Icc.mpr (by omega)⟩,show index w+(index z-index w)=index z by omega⟩

def missed (α : I → ℕ → ℤ) (σ : F →+* ℂ) (z : I → F) (R V : Finset ℂ) (i : I) :=
  α i 1 + 32 ≤ α i 3 ∧ index (σ (z i)) ∉ around R V

set_option maxHeartbeats 4000000 in
lemma count_missed {R V : Finset ℂ} (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m))
    (hα : Chart σ r (T x z) K m α) (hm : 1 ≤ m)
    (g : I → ℂ) (f' : J → ℂ)
    (hu : ∀ i ∈ a, g i ∈ R ∧ ‖σ (T x z i)-g i‖ ≤ 4*radAt (α i 3))
    (hw : ∀ k ∈ l, f' k ∈ V ∧ ‖σ (y k)-f' k‖ ≤ 4*radAt (β k 4))
    (hk : ∀ i ∈ a, ∀ k ∈ l, α i 3 ≤ β k 4 + index (σ (z i))+8)
    (hbad : ∀ i ∈ a, missed α σ z R V i) :
    ∀ w ∈ a ×ˢ l, ((blocks (a ×ˢ l) (addObs x z y) w).image
      (row (tag σ (T x z) α 1))).card ≤ 8 := by
  intro w _
  let C := blocks (a ×ˢ l) (addObs x z y) w
  have sub : ∀ i ∈ C, i.1 ∈ a ∧ i.2 ∈ l := fun _ hi => mem_product.mp (cell_iff.mp hi).1
  have same : ∀ i ∈ C, z i.1 = z w.1 := fun _ hi => (Prod.mk.inj (cell_iff.mp hi).2).2
  have nz : ∀ i ∈ C, σ (z i.1) ≠ 0 := fun _ hi =>
    (map_ne_zero σ).mpr (h.nz _ (light_sub _ _ _ (ha (sub _ hi).1)))
  apply exceptional_eight (s := r) (f := fun i => σ (T x z i)) (cap := r.card/K 1)
    C (fun i => σ (T x z i.1)) (fun i => σ (y i.2)) (fun i => g i.1)
    (fun i => f' i.2) (σ (x w.1 + y w.2)) (σ (z w.1))
    (fun i => -(α i.1 1)) (fun i => radAt (α i.1 3))
  · intro i hi
    have he : x i.1 + y i.2 = x w.1 + y w.2 := (Prod.mk.inj (cell_iff.mp hi).2).1
    rw [← same i hi,← he]
    exact mul_id σ x z y i.1 i.2
  · exact fun i hi => hα.scale_at _ hm _ (ha (sub i hi).1)
  · intro i hi
    have hh := (hbad i.1 (sub i hi).1).1
    have ht := rad_anti (show α i.1 1 ≤ α i.1 3 - (32:ℕ) by omega)
    rw [rad_times] at ht
    exact ht
  · exact fun i hi => (hu _ (sub i hi).1).2
  · intro i hi
    rw [← same i hi]
    exact representative_error (hw _ (sub i hi).2).2 (radius_wide (nz i hi)
      (hk _ (sub i hi).1 _ (sub i hi).2))
  · intro i hi k hk'
    rw [← same i hi]
    exact fun u => (hbad _ (sub i hi).1).2 (around_mem (nz i hi)
      (hu _ (sub i hi).1).1 (hu _ (sub k hk').1).1
      (hw _ (sub i hi).2).1 (hw _ (sub k hk').2).1 u)

def archCap (K : ℕ → ℕ) := K 3 ^ 2 * K 4 ^ 2 * 5 + 49

set_option maxHeartbeats 4000000 in
lemma covering {R V : Finset ℂ} {D : ℕ → ℤ} (hm : 4 ≤ m)
    (hα : Chart σ r (T x z) K m α)
    (hR : R.card ≤ K 3) (hV : V.card ≤ K 4)
    (hfit : ∀ i ∈ a, Aligned α D (fun i => index (σ (z i))) 8 m i)
    (hn : ∀ i ∈ a, ¬ missed α σ z R V i) :
    ∃ L : F → Finset ℤ, (∀ t, (L t).card ≤ archCap K) ∧
      ∀ i ∈ a, index (σ (z i)) ∈ L (T x z i) := by
  have h : ∀ t : F, ∃ S : Finset ℤ, S.card ≤ archCap K ∧
      ∀ i ∈ a, T x z i = t → index (σ (z i)) ∈ S := by
    intro t
    by_cases he : ∃ i ∈ a, T x z i = t
    · obtain ⟨i,hi,rfl⟩ := he
      let B := Icc (α i 1 - D 2 - 8) (α i 1 - D 2 + 40)
      refine ⟨around R V ∪ B,(card_union_le _ _).trans (Nat.add_le_add ?_ ?_),?_⟩
      · exact (around_size R V).trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.pow_le_pow_left hR 2) (Nat.pow_le_pow_left hV 2)))
      · unfold B
        rw [Int.card_Icc]
        omega
      intro u hu hT
      have h1 : α u 1 ≤ D 2 + index (σ (z u)) + 8 := (hfit u hu 1 (by omega)).2
      have h2 : D 2 + index (σ (z u)) ≤ α u 3 + 8 := (hfit u hu 2 (by omega)).1
      apply mem_union.mpr
      by_cases hb : α u 1 + 32 ≤ α u 3
      · exact Or.inl (by by_contra ha; exact hn u hu ⟨hb,ha⟩)
      right
      apply mem_Icc.mpr
      rw [← hα.same u i hT]
      omega
    · exact ⟨∅,by simp,fun i hi he' => (he ⟨i,hi,he'⟩).elim⟩
  choose L hl using h
  exact ⟨L,fun t => (hl t).1,fun i hi => (hl _).2 i hi rfl⟩

 
set_option maxHeartbeats 4000000 in
theorem arch_lists (σ : F →+* ℂ) (h : Context r b x z y e c K m)
    (hm : 4 ≤ m) (h2 : 2 ≤ K 0) :
    ∃ A ⊆ r, ((r \ A).card:ℝ) ≤ (8*m+5)*c*r.card ∧
    ∃ L : F → Finset ℤ, (∀ t, (L t).card ≤ archCap K) ∧
      ∀ i ∈ A, index (σ (z i)) ∈ L (T x z i) := by
  obtain ⟨α,hα⟩ := make_chart σ h.nr (T x z) h.inc h2 m
  obtain ⟨β,hβ⟩ := make_chart σ h.ns y h.inc h2 m
  obtain ⟨D,G,hG,hsize,hfit,hY⟩ := align h (no_mismatch h hα hβ)
  let P := light r (T x z) (K m)
  let Q := light b y (K m)
  let l := Q.filter (fun k => D 4 ≤ β k 4)
  obtain ⟨g,hg,hu⟩ := hα.representatives (show 3 ≤ m by omega) (h.pos 3)
  obtain ⟨f,hf,hw⟩ := hβ.representatives hm (h.pos 4)
  let R := P.image g
  let V := Q.image f
  have hl : l ⊆ b := (filter_subset _ _).trans (light_sub ..)
  have hleft : G ⊆ r := hG.trans (light_sub ..)
  have move : ∀ a ⊆ G, (∀ i ∈ a, missed α σ z R V i) →
      Big (r ×ˢ b) (a ×ˢ l) c → False := by
    intro a ha hbad hb
    have ha' := ha.trans hG
    have hm' : 1 ≤ m := by omega
    apply cut_row h (ha.trans hleft) hl hb (j := 0) (hα.thin hm' ha') (hα.det_tag a _)
    apply info_of_list
    intro w hmem
    have low : (8:ℝ) ≤ 16*(K 0:ℝ) := by
      have hbase : (1:ℝ) ≤ K 0 := by exact_mod_cast h.base
      linarith
    apply le_trans _ low
    have hw' := count_missed (β := β) (l := l) h ha' hα hm' g f
      (fun i hi => ⟨mem_image_of_mem _ (ha' hi),hu i (ha' hi)⟩)
      (fun k hk => ⟨mem_image_of_mem _ (mem_filter.mp hk).1,hw k (mem_filter.mp hk).1⟩)
      (fun i hi k hk => by
        have hh : α i 3 ≤ D 4 + index (σ (z i)) + 8 := (hfit _ (ha hi) 3 (by omega)).2
        have hy : D 4 ≤ β k 4 := (mem_filter.mp hk).2
        omega) hbad w hmem
    exact_mod_cast hw'
  obtain ⟨A,hA,hloss,hn⟩ := remove_small h hsize (missed α σ z R V) (hY 4) move
  exact ⟨A,hA.trans hleft,hloss,covering hm hα hg hf (fun i hi => hfit i (hA hi)) hn⟩

end
end InfiniteScales
end

section
namespace RetainedEntropy
noncomputable section
open Classical Finset FiniteInformation TailWeights RectanglePartitions

variable {Ω A B C D E : Type} {s t : Finset Ω} {p : Ω → A} {i j : Ω}
variable {U : Ω → A} {W : Ω → B} {X : Ω → C} {ℓ : Ω → D} {f : Ω → E}
variable {δ e L H R : ℝ}

def mask (t : Finset Ω) (q : Ω → A) (i : Ω) : A × Option Ω :=
  (q i, if i ∈ t then none else some i)

set_option maxHeartbeats 4000000 in
lemma mask_prior (t s : Finset Ω) (q : Ω → A) : det s (mask t q) q :=
  fun _ _ _ _ h => (Prod.mk.inj h).1

set_option maxHeartbeats 4000000 in
lemma mask_bad (h : i ∉ t) (hi : i ∈ s) (q : Ω → A) :
    co s (mask t q) i = 1 := by
  apply fixed_co hi
  intro j _ hj
  have he : (if j ∈ t then none else some j) = (if i ∈ t then none else some i) :=
    (Prod.mk.inj hj).2
  rw [ite_eq_right h] at he
  split at he
  · contradiction
  exact Option.some.inj he

set_option maxHeartbeats 4000000 in
lemma mask_vol (ht : t ⊆ s) (q : Ω → A) :
    vol t q ≤ vol s (mask t q) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (f := fun i => Real.log
    (co s (mask t q) i)) (fun _ hi _ => Real.log_nonneg (co_one hi _)))
  apply sum_le_sum
  intro i hi
  apply Real.log_le_log (co_pos hi q)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro j hj
  obtain ⟨hj,eq⟩ := cell_iff.mp hj
  exact cell_iff.mpr ⟨ht hj,by simp only [mask,eq,ite_eq_left hj,ite_eq_left hi]⟩

set_option maxHeartbeats 4000000 in
lemma info_sub (ht : t ⊆ s) (u : Ω → A) (f : Ω → E) :
    info t f u ≤ info s f u := by
  rcases eq_empty_or_nonempty t with rfl|⟨i,hi⟩
  · simpa [info,vol] using nonneg s f u
  let g : Ω → Bool := fun i => decide (i ∈ t)
  have ht' : cell s g true = t := by
    ext j
    simp [cell,g,and_iff_right_of_imp (show j ∈ t → j ∈ s from fun hj => ht hj)]
  have he : true ∈ s.image g := mem_image.mpr ⟨i,ht hi,by simp [g,hi]⟩
  apply le_trans _ (FiniteInformation.monotone (f := f) (s := s)
    (p := pair g u) second_det)
  have hd : @image Ω Bool (fun _ _ => Classical.propDecidable _) g s = s.image g := by congr; exact Subsingleton.elim _ _
  rw [← cells_info,hd]
  simpa only [ht'] using single_le_sum (f := fun a => info (cell s g a) f u)
    (fun _ _ => nonneg ..) he

set_option maxHeartbeats 4000000 in
lemma vol_ent (s : Finset Ω) (g : Ω → A) :
    vol s g + ent s g = s.card * Real.log s.card := by
  have ha : vol s (null Ω) = s.card * Real.log s.card := by
    simp [vol,co,cell,null]
  have hb : vol s (pair (null Ω) g) = vol s g :=
    same_vol second_det (pair_det (fun _ _ _ _ _ => rfl) (obs_self s g))
  unfold ent info
  rw [ha,hb]
  ring

set_option maxHeartbeats 4000000 in
lemma vol_lower (s : Finset Ω) (g : Ω → A) :
    s.card * (Real.log s.card - Real.log (s.image g).card) ≤ vol s g := by
  linarith [vol_ent s g,ent_size s g]

set_option maxHeartbeats 4000000 in
lemma vol_restrict (ht : t ⊆ s) (g : Ω → A) :
    t.card * (Real.log s.card - Real.log (s.image g).card) - s.card ≤ vol t g := by
  rcases eq_empty_or_nonempty t with rfl|hne
  · simp [vol]
  have hp : (0:ℝ) < t.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hq : (0:ℝ) < s.card := hp.trans_le (Nat.cast_le.mpr (card_le_card ht))
  have h : (t.card:ℝ) * (Real.log s.card - Real.log t.card) ≤ s.card := by
    have hx := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hx
    have hy := mul_le_mul_of_nonneg_left hx hp.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hy
    linarith
  have hy := Real.log_le_log (show (0:ℝ) < (t.image g).card from
    Nat.cast_pos.mpr (card_pos.mpr (hne.image g)))
    (Nat.cast_le.mpr (card_le_card (image_mono g ht)))
  linarith [mul_le_mul_of_nonneg_left hy hp.le,vol_lower t g]

set_option maxHeartbeats 4000000 in
lemma retained (ht : t ⊆ s) (h : info t f (pair W ℓ) ≤ t.card * H) :
    t.card * (Real.log s.card - Real.log (s.image W).card - H) - s.card -
      info s ℓ W ≤ vol s (mask t (pair (pair W ℓ) f)) := by
  apply le_trans _ (mask_vol ht _)
  have hv := vol_restrict ht W
  have hu := info_sub ht W ℓ
  unfold info at h hu ⊢
  linarith

set_option maxHeartbeats 4000000 in
lemma cells_card (s : Finset Ω) (p : Ω → A) :
    ∑ a ∈ s.image p, ((cell s p a).card : ℝ) = s.card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using by_cells s p (fun _ => (1:ℝ))

set_option maxHeartbeats 4000000 in
lemma cells_mass (s : Finset Ω) (p : Ω → A) (P : Ω → Prop) :
    ∑ a ∈ s.image p, mass (cell s p a) P = mass s P :=
  by_cells s p (bit P)

set_option maxHeartbeats 4000000 in
lemma mass_glue {P : Ω → Prop} (h : ∀ a, mass (cell s p a) P ≤
    R * (cell s p a).card) : mass s P ≤ R * s.card := by
  rw [← cells_mass s p,← cells_card s p,mul_sum]
  exact sum_le_sum fun a _ => h a

set_option maxHeartbeats 4000000 in
lemma mass_union {Λ : Type} [Fintype Λ] {P : Λ → Ω → Prop}
    (h : ∀ a, mass s (P a) ≤ R) :
    mass s (fun i => ∃ a, P a i) ≤ Fintype.card Λ * R := by
  let B := fun a => s.filter (P a)
  have hs : (s.filter (fun i => ∃ a, P a i)) ⊆ univ.biUnion B := by
    intro i hi
    obtain ⟨hi,a,ha⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨a,mem_univ a,mem_filter.mpr ⟨hi,ha⟩⟩
  rw [SeparateHistories.mass_of_decision]
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
  rw [Nat.cast_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ)
    (f := fun a => ((B a).card:ℝ)) (g := fun _ => R)
    (fun a _ => by simpa only [mass_card,B] using h a)

set_option maxHeartbeats 4000000 in
lemma split_upper {P : Ω → Prop} {G : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hp : Real.log s.card ≤ G)
    (h : ∀ a, info (cell s ℓ a) X U ≤ (cell s ℓ a).card * H ∨
      ((cell s ℓ a).card:ℝ) ≤ mass (cell s ℓ a) P + R * (cell s ℓ a).card)
    (hR : 0 ≤ R) :
    info s X U ≤ info s ℓ U + s.card*H + (mass s P + R*s.card)*G := by
  have hv : info s X U ≤ info s ℓ U + info s X (pair ℓ U) := by
    apply (sub_info _ _ _ _).trans
    exact add_le_add le_rfl (FiniteInformation.monotone
      (pair_det second_det first_det))
  apply hv.trans
  rw [← cells_info,add_assoc]
  apply add_le_add le_rfl
  rw [← cells_card s ℓ,← cells_mass s ℓ,mul_sum,← sum_add_distrib,sum_mul,
    sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  rcases h a with he|hb
  · exact he.trans (le_add_of_nonneg_right (mul_nonneg
      (add_nonneg (mass_nonneg ..) (mul_nonneg hR (Nat.cast_nonneg _))) hG))
  have hlog : Real.log (cell s ℓ a).card ≤ G := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (Real.log_le_log (co_pos hi ℓ)
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))).trans hp
  apply le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) hH)
  exact (conditioning ..).trans ((marginal_le ..).trans
    ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hb hG)))

set_option maxHeartbeats 4000000 in
lemma vector_info {Λ : Type} [Fintype Λ] {d M : ℕ} (hd : Fintype.card Λ ≤ d)
    (hm : 1 ≤ M) (g : Ω → Λ → ℤ)
    (cover : ∀ a, ∀ y, ∀ k : Λ, ∃ S : Finset ℤ, S.card ≤ M ∧
      ∀ i ∈ s, ℓ i = a → W i = y → g i k ∈ S) :
    info s g (pair W ℓ) ≤ s.card * Real.log (↑(M^d) : ℝ) := by
  apply info_of_list
  intro i _
  choose R hR using cover (ℓ i) (W i)
  have hs : (blocks s (pair W ℓ) i).image g ⊆ Fintype.piFinset R := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨hj,he⟩ := cell_iff.mp hj
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    exact Fintype.mem_piFinset.mpr (fun k => (hR k).2 j hj h2 h1)
  apply Nat.cast_le.mpr
  apply (card_le_card hs).trans
  rw [Fintype.card_piFinset]
  exact (prod_le_prod (s := univ) (f := fun k => (R k).card) (g := fun _ => M)
    (fun k _ => (hR k).1)).trans (by
      rw [prod_const,card_univ]; exact Nat.pow_le_pow_right hm hd)

def allowance (δ : ℝ) : ℝ := δ^2 / 1000

set_option maxHeartbeats 4000000 in
lemma allowance_pos (hδ : 0 < δ) : 0 < allowance δ := by
  unfold allowance
  positivity

set_option maxHeartbeats 4000000 in
lemma arithmetic {r t u v x y P T : ℝ}
    (hδ : 0 < δ) (hone : δ ≤ 1) (hL : 0 < L) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hR : R ≤ δ/16) (hH : H ≤ δ*L/8) (hT : T ≤ δ*L/2)
    (hc : r + u + v ≤ 4*allowance δ*r*L)
    (hx : r * (δ*L) ≤ x) (hy : δ*L ≤ y)
    (ha : x ≤ u+r*H+(t+R*r)*(3*L))
    (hb : t * (y - T) - r - v ≤ P) :
    50 * allowance δ * r * L ≤ P := by
  have h : allowance δ ≤ δ/1000 := by unfold allowance; nlinarith
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ r * L by positivity)
  have h2 := mul_le_mul_of_nonneg_right hR (show 0 ≤ r*L by positivity)
  have h3 := mul_le_mul_of_nonneg_left hH hr
  have ht' : δ*r/6 ≤ t := by
    apply le_of_mul_le_mul_right _ hL
    linarith
  have hh := mul_le_mul_of_nonneg_right ht' (show 0 ≤ δ*L by positivity)
  have hq := mul_le_mul_of_nonneg_left (show δ*L/2 ≤ y - T by linarith) ht
  unfold allowance at hc ⊢
  linarith

structure Scarcity (s : Finset Ω) (X : Ω → C) (U : Ω → A) (W : Ω → B) (δ L : ℝ) :
    Prop where
  positive : 0 < δ
  atMost : δ ≤ 1
  height : 0 < L
  size : Real.log s.card ≤ 3*L
  sumSmall : s.card * (δ*L) ≤ info s X U
  prodSmall : δ*L ≤ Real.log s.card - Real.log (s.image W).card

 
set_option maxHeartbeats 4000000 in
theorem surviving {c T : ℝ} {P : Ω → Prop}
    (h : Scarcity s X U W δ L) (hR : 0 ≤ R) (hR' : R ≤ δ/16)
    (hH : 0 ≤ H) (hH' : H ≤ δ*L/8) (hT : T ≤ δ*L/2)
    (hc : 1+8/c ≤ allowance δ*L)
    (hh : info s ℓ U + info s ℓ W ≤
      allowance δ * (s.card * Real.log s.card) + s.card * (8/c))
    (he : ∀ a, info (cell s ℓ a) X U ≤ (cell s ℓ a).card * H ∨
      ((cell s ℓ a).card:ℝ) ≤ mass (cell s ℓ a) P + R * (cell s ℓ a).card)
    (hf : info (s.filter P) f (pair W ℓ) ≤ (s.filter P).card * T) :
    50 * allowance δ * s.card * L ≤ vol s (mask (s.filter P) (pair (pair W ℓ) f)) := by
  have ht := split_upper (show 0 ≤ 3*L by linarith [h.height]) hH h.size he hR
  rw [mass_card] at ht
  have hp : 0 ≤ allowance δ * s.card :=
    mul_nonneg (allowance_pos h.positive).le (Nat.cast_nonneg _)
  have hcost : (s.card:ℝ) + info s ℓ U + info s ℓ W ≤ 4*allowance δ*s.card*L := by
    linarith [mul_le_mul_of_nonneg_left h.size hp,mul_le_mul_of_nonneg_left hc
      (Nat.cast_nonneg s.card : (0:ℝ) ≤ s.card)]
  exact arithmetic h.positive h.atMost h.height (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (nonneg ..) (nonneg ..) hR' hH' hT hcost h.sumSmall h.prodSmall ht
    (retained (filter_subset _ _) hf)

end
end RetainedEntropy
end

section
namespace LocalRefinement
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open RectanglePartitions ComparisonEngine RetainedEntropy LocalSumProduct
open FiniteScales (Val)
variable {I J F Λ : Type} [Field F] {r : Finset I} {b : Finset J}
variable {x z : I → F} {y : J → F} {K : ℕ → ℕ} {m n d M : ℕ} {δ L ρ c : ℝ}
variable {v : Val F} {σ : Λ → F →+* ℂ} {Z : Ω → F}

def loss (m : ℕ) (c : ℝ) : ℝ := (8*m+5)*c

def finiteCap (K : ℕ → ℕ) (n : ℕ) := K (2*n+3)^2 * K (2*n+4)^2

def profile (σ : Λ → F →+* ℂ) (Z : Ω → F) (i : Ω) (k : Λ) :=
  InfiniteScales.index (σ k (Z i))

def Addresses (s : Finset Ω) (p : Ω → A) (Z : Ω → F) (v : Val F)
    (n M : ℕ) (ρ : ℝ) : Prop :=
  ∃ B : Ω → Prop, mass s B ≤ ρ * s.card ∧
  ∀ i ∈ s, ∃ R : Finset F, (0:F) ∉ R ∧ R.card ≤ M ∧
    ∀ j ∈ blocks s p i, ¬ B j → ∀ u ∈ blocks s p i, ¬ B u →
    ∀ w ∈ blocks s p i, ¬ B w → ∀ g : ℤ, 0 < g →
      g ≤ (n:ℤ) * (ord v (Z w) - ord v (Z u)) → ∃ t ∈ R, Rel v g (Z j) t

structure Setup (δ L c ρ : ℝ) (K : ℕ → ℕ) (m d : ℕ) : Prop where
  ep : 0 < allowance δ
  cp : 0 < c
  cs : c ≤ 1/4
  inc : StrictMono K
  two : 2 ≤ K 0
  gap : ∀ j, Gap (allowance δ) c (K j) (K (j+1))
  localLoss : loss m c ≤ ρ
  globalLoss : d * ρ ≤ δ/16
  cap : Real.log (K m) ≤ δ*L/8
  tags : Real.log (↑(InfiniteScales.archCap K ^ d):ℝ) ≤ δ*L/2
  pay : 1 + 8/c ≤ allowance δ*L

def IsHard (x z : I → F) (y : J → F) (δ c : ℝ) (K : ℕ → ℕ)
    (m : ℕ) (s : Finset (I × J)) :=
  Hard (side x) (addObs x z y) (mulObs x z y) (allowance δ) c (Real.log (K m)) s

variable {t : Finset (I × J)}

set_option maxHeartbeats 4000000 in
lemma Addresses.refine {q : Ω → B} (h : Addresses s p Z v n M ρ)
    (hd : det s q p) : Addresses s q Z v n M ρ := by
  obtain ⟨bad,hb,hr⟩ := h
  refine ⟨bad,hb,?_⟩
  intro i hi
  have hs : blocks s q i ⊆ blocks s p i := by
    intro j hj
    obtain ⟨hj,he⟩ := cell_iff.mp hj
    exact cell_iff.mpr ⟨hj,hd j hj i hi he⟩
  obtain ⟨R,h0,hm,hh⟩ := hr _ hi
  exact ⟨R,h0,hm,fun j hj bj u hu bu w hw bw =>
    hh j (hs hj) bj u (hs hu) bu w (hs hw) bw⟩

set_option maxHeartbeats 4000000 in
lemma Setup.rho (h : Setup δ L c ρ K m d) : 0 ≤ ρ := by
  apply le_trans _ h.localLoss
  unfold loss
  have := h.cp
  positivity

set_option maxHeartbeats 4000000 in
lemma Setup.make (h : Setup δ L c ρ K m d) (hz : ∀ i, z i ≠ 0)
    (ht : IsHard x z y δ c K m t) :
    ∃ r : Finset I, ∃ b : Finset J, t = r ×ˢ b ∧
      Context r b x z y (allowance δ) c K m := by
  have he : t.Nonempty := nonempty_iff_ne_empty.mpr
    (fun hu => ht.2.1 (by rw [hu]; apply easy_empty))
  refine ⟨_,_,ht.1.product.symm,he.image _,he.image _,fun i _ => hz i,
    h.cp,h.cs,h.ep,h.inc,le_trans (by decide : 1 ≤ 2) h.two,h.gap,?_⟩
  rw [ht.1.product]
  exact ht

set_option maxHeartbeats 4000000 in
lemma missing {r' : Finset I} (_hr : r' ⊆ r) (b : Finset J)
    (h : ((r \ r').card : ℝ) ≤ ρ * r.card) :
    mass (r ×ˢ b) (fun i => i.1 ∉ r') ≤ ρ * (r ×ˢ b).card := by
  have he : ((r ×ˢ b).filter (fun i => i.1 ∉ r')) = (r \ r') ×ˢ b := by
    ext i
    simp only [mem_filter,mem_product,mem_sdiff]
    tauto
  rw [SeparateHistories.mass_of_decision,he,card_product,card_product,Nat.cast_mul,
    Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma one_arch (h : Setup δ L c ρ K m d) (hz : ∀ i, z i ≠ 0)
    (ht : IsHard x z y δ c K m t) (hm : 4 ≤ m) (φ : F →+* ℂ) :
    ∃ S : F → Finset ℤ, (∀ a, (S a).card ≤ InfiniteScales.archCap K) ∧
      mass t (fun i => InfiniteScales.index (φ (z i.1)) ∉ S (T x z i.1)) ≤ ρ*t.card := by
  obtain ⟨r,b,rfl,ctx⟩ := h.make hz ht
  obtain ⟨a,ha,hs,R,hR,he⟩ := InfiniteScales.arch_lists φ ctx hm h.two
  refine ⟨R,hR,le_trans (mass_mono ?_) (missing ha b
    (hs.trans (mul_le_mul_of_nonneg_right h.localLoss (Nat.cast_nonneg _))))⟩
  intro i _ hi hi'
  exact hi (he _ hi')

set_option maxHeartbeats 4000000 in
lemma arch_size : (1:ℕ) ≤ InfiniteScales.archCap K := by
  unfold InfiniteScales.archCap
  omega

set_option maxHeartbeats 4000000 in
lemma arch_cover [Fintype Λ] (h : Setup δ L c ρ K m d)
    (hz : ∀ i, z i ≠ 0) (ht : IsHard x z y δ c K m t)
    (hm : 4 ≤ m) (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d) :
    ∃ S : Λ → F → Finset ℤ, (∀ k a, (S k a).card ≤ InfiniteScales.archCap K) ∧
      (t.card:ℝ) ≤ mass t (fun i => ∀ k, profile σ (side z) i k ∈ S k (T x z i.1)) +
        d * ρ * t.card := by
  choose S hS using fun k => one_arch h hz ht hm (σ k)
  let P : I × J → Prop := fun i => ∀ k, profile σ (side z) i k ∈ S k (T x z i.1)
  refine ⟨S,fun k => (hS k).1,?_⟩
  have hv := mass_union (s := t)
    (P := fun k i => profile σ (side z) i k ∉ S k (T x z i.1))
    (R := ρ*t.card) (fun k => (hS k).2)
  have hb : mass t (fun i => ¬ P i) ≤ d * ρ * t.card := by
    simp only [P,not_forall]
    rw [mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
      (mul_nonneg h.rho (Nat.cast_nonneg _)))
  apply le_trans _ (add_le_add le_rfl hb)
  change _ ≤ mass t P + mass t (fun i => ¬P i)
  rw [SeparateHistories.mass_of_decision,SeparateHistories.mass_of_decision,
    ← Nat.cast_add,card_filter_add_card_filter_not]

 
set_option maxHeartbeats 4000000 in
lemma block_addresses (h : Setup δ L c ρ K (2*n+4) d) (hz : ∀ i, z i ≠ 0)
    (v : Val F) (x : I → F) (y : J → F) (t : Finset (I × J)) :
    ∃ (bad : I × J → Prop) (R : Finset F), mass t bad ≤ ρ*t.card ∧
      (0:F) ∉ R ∧ R.card ≤ finiteCap K n ∧
      (IsHard x z y δ c K (2*n+4) t →
       ∀ i ∈ t, ¬bad i → ∀ u ∈ t, ¬bad u → ∀ w ∈ t, ¬bad w →
         T x z u.1 = T x z w.1 →
         ∀ g : ℤ, 0 < g → g ≤ (n:ℤ) * (ord v (z w.1) - ord v (z u.1)) →
           ∃ a ∈ R, Rel v g (z i.1) a) := by
  by_cases ht : IsHard x z y δ c K (2*n+4) t
  · obtain ⟨r,b,rfl,ctx⟩ := h.make hz ht
    obtain ⟨A,hA,hm,R,h0,hR,hh⟩ := FiniteScales.finite_lists v ctx h.two
    exact ⟨fun i => i.1 ∉ A,R,missing hA b
      (hm.trans (mul_le_mul_of_nonneg_right h.localLoss (Nat.cast_nonneg _))),
      h0,hR,fun _ i _ bi u _ bu w _ bw =>
        hh i.1 (not_not.mp bi) u.1 (not_not.mp bu) w.1 (not_not.mp bw)⟩
  · refine ⟨fun _ => False,∅,?_,by simp,by simp,fun ht' => (ht ht').elim⟩
    simpa [mass_card] using mul_nonneg h.rho (Nat.cast_nonneg t.card : (0:ℝ) ≤ t.card)

variable [Fintype I] [Fintype J] {ℓ : I × J → A} {q : I × J → B}

set_option maxHeartbeats 4000000 in
lemma all_addresses (h : Setup δ L c ρ K (2*n+4) d) (hz : ∀ i, z i ≠ 0)
    (v : Val F) (hl : det univ q ℓ)
    (hw : det univ q (mulObs x z y))
    (hp : ∀ i, ¬ IsHard x z y δ c K (2*n+4) (blocks univ ℓ i) →
      ∀ j, q j = q i → j = i) :
    Addresses univ q (side z) v n (finiteCap K n) ρ := by
  choose B R hB using fun a => block_addresses h hz v x y (cell univ ℓ a)
  let bad := fun i => B (ℓ i) i
  have hb : mass univ bad ≤ ρ*(univ : Finset (I × J)).card := by
    apply mass_glue (p := ℓ)
    intro a
    apply le_trans _ (hB a).1
    apply mass_mono
    intro i hi
    unfold bad
    rw [(cell_iff.mp hi).2]
    exact id
  refine ⟨bad,hb,?_⟩
  intro i hi
  have hs : ∀ j ∈ blocks univ q i, ¬bad j →
      j ∈ cell univ ℓ (ℓ i) ∧ ¬ B (ℓ i) j ∧ T x z j.1 = T x z i.1 := by
    intro j hj bj
    obtain ⟨hj,he⟩ := cell_iff.mp hj
    have hk := hl j hj i hi he
    unfold bad at bj
    rw [hk] at bj
    exact ⟨cell_iff.mpr ⟨hj,hk⟩,bj,(Prod.mk.inj (hw j hj i hi he)).1⟩
  obtain ⟨_,h0,hR,hprec⟩ := hB (ℓ i)
  refine ⟨R (ℓ i),h0,hR,?_⟩
  intro j hj bj u hu bu w hw' bw g hg hg'
  by_cases ha : IsHard x z y δ c K (2*n+4) (blocks univ ℓ i)
  · obtain ⟨hj',bj',_⟩ := hs j hj bj
    obtain ⟨hu',bu',eu⟩ := hs u hu bu
    obtain ⟨hw'',bw',ew⟩ := hs w hw' bw
    exact hprec ha j hj' bj' u hu' bu' w hw'' bw' (eu.trans ew.symm) g hg hg'
  · rw [hp i ha u (cell_iff.mp hu).2,hp i ha w (cell_iff.mp hw').2,sub_self,
      mul_zero] at hg'
    exact (hg.not_ge hg').elim

variable [Fintype Λ]

abbrev Stage (Ω F Λ : Type) := (((F × F) × Finset Ω) × (Λ → ℤ)) × Option Ω

set_option maxHeartbeats 4000000 in
lemma whole_arch (h : Setup δ L c ρ K m d) (hz : ∀ i, z i ≠ 0)
    (hm : 4 ≤ m) (x : I → F) (y : J → F) (ℓ : I × J → A)
    (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d) :
    ∃ P : I × J → Prop,
      (∀ i, P i → IsHard x z y δ c K m (blocks univ ℓ i)) ∧
      (∀ a, IsHard x z y δ c K m (cell univ ℓ a) →
        ((cell univ ℓ a).card:ℝ) ≤ mass (cell univ ℓ a) P + d*ρ*(cell univ ℓ a).card) ∧
      info (univ.filter P) (profile σ (side z)) (pair (mulObs x z y) ℓ) ≤
        (univ.filter P).card * Real.log (↑(InfiniteScales.archCap K ^ d):ℝ) := by
  have has : ∀ a, ∃ S : Λ → F → Finset ℤ,
      (∀ k b, (S k b).card ≤ InfiniteScales.archCap K) ∧
      (IsHard x z y δ c K m (cell univ ℓ a) →
       ((cell univ ℓ a).card:ℝ) ≤
         mass (cell univ ℓ a) (fun i => ∀ k, profile σ (side z) i k ∈ S k (T x z i.1)) +
         d*ρ*(cell univ ℓ a).card) := by
    intro a
    by_cases ht : IsHard x z y δ c K m (cell univ ℓ a)
    · obtain ⟨S,hS,hs⟩ := arch_cover h hz ht hm σ hd
      exact ⟨S,hS,fun _ => hs⟩
    · exact ⟨fun _ _ => ∅,by simp,fun ht' => (ht ht').elim⟩
  choose S hS using has
  let P : I × J → Prop := fun i => IsHard x z y δ c K m (blocks univ ℓ i) ∧
    ∀ k, profile σ (side z) i k ∈ S (ℓ i) k (T x z i.1)
  refine ⟨P,fun i hi => hi.1,?_,?_⟩
  · intro a ha
    apply ((hS a).2 ha).trans
    apply add_le_add _ le_rfl
    apply mass_mono
    intro i hi hh
    unfold P blocks
    rw [(cell_iff.mp hi).2]
    exact ⟨ha,hh⟩
  · apply vector_info hd arch_size
    intro a w k
    refine ⟨S a k w.1,(hS a).1 k _,?_⟩
    intro i hi he hw
    have hv : T x z i.1 = w.1 := congrArg Prod.fst hw
    rw [← he,← hv]
    have hiP : P i := by simpa only [mem_filter,mem_univ,true_and] using hi
    exact hiP.2 k

set_option maxHeartbeats 4000000 in
lemma mask_eq {q : Ω → A} (hn : i ∉ s) (he : mask s q j = mask s q i) : j = i := by
  have hh : (if j ∈ s then none else some j) = (if i ∈ s then none else some i) :=
    (Prod.mk.inj he).2
  rw [ite_eq_right hn] at hh
  split at hh
  · contradiction
  exact Option.some.inj hh

 
set_option maxHeartbeats 4000000 in
theorem initial (h : Setup δ L c ρ K (2*n+4) d) (hz : ∀ i, z i ≠ 0)
    (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d)
    (hs : Scarcity univ (side x) (addObs x z y) (mulObs x z y) δ L) :
    ∃ q : I × J → Stage (I × J) F Λ,
      det univ q (mulObs x z y) ∧ det univ q (profile σ (side z)) ∧
      50 * allowance δ * (univ : Finset (I × J)).card * L ≤ vol univ q ∧
      ∀ v : Val F, Addresses univ q (side z) v n (finiteCap K n) ρ := by
  let m := 2*n+4
  let U := addObs x z y
  let W := mulObs x z y
  let X := side (J := J) x
  let g := profile σ (side (J := J) z)
  obtain ⟨ℓ,hcost,hl⟩ := divide X U W (Real.log (K m)) h.cp h.ep.le box_univ
  obtain ⟨P,hP,hA,hg⟩ := whole_arch h hz (by omega) x y ℓ σ hd
  let q := mask (univ.filter P) (pair (pair W ℓ) g)
  have hd0 : det univ q (pair (pair W ℓ) g) := mask_prior _ _ _
  have hw : det univ q W := (hd0.trans first_det).trans first_det
  refine ⟨q,hw,hd0.trans second_det,?_,?_⟩
  · have ht : (1:ℝ) ≤ K m := by
      exact_mod_cast (show 1 ≤ K m from (show 1 ≤ 2 by decide).trans
        (h.two.trans (h.inc.monotone (Nat.zero_le m))))
    apply surviving hs (mul_nonneg (Nat.cast_nonneg _) h.rho) h.globalLoss
      (Real.log_nonneg ht) h.cap h.tags h.pay hcost _ hg
    intro a
    by_cases hn : (cell univ ℓ a).Nonempty
    · obtain ⟨i,hi⟩ := hn
      obtain ⟨hi,rfl⟩ := cell_iff.mp hi
      exact (hl i (mem_univ _)).imp id (hA (ℓ i))
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact Or.inl (easy_empty X U _)
  · intro v
    apply all_addresses h hz v ((hd0.trans first_det).trans second_det) hw
    intro i hi j he
    have hn : i ∉ univ.filter P := fun h' => hi (hP i (mem_filter.mp h').2)
    exact mask_eq hn he

set_option maxHeartbeats 4000000 in
lemma choose_setup (hδ : 0 < δ) (hr : 0 < ρ) (hs : d*ρ ≤ δ/16) (m : ℕ) :
    ∃ (c : ℝ) (K : ℕ → ℕ) (L₀ : ℝ),
      ∀ L ≥ L₀, Setup δ L c ρ K m d := by
  let c := min (1/4) (ρ/(8*(m:ℝ)+5))
  have hcp : 0 < c := by unfold c; positivity
  have he := allowance_pos hδ
  obtain ⟨K,hK,h1,hg⟩ := choose_thresholds _ _ he hcp
  let K' := fun j => K (j+1)
  let H := Real.log (K' m)
  let T := Real.log (↑(InfiniteScales.archCap K' ^ d):ℝ)
  refine ⟨c,K',max (max (8*H/δ) (2*T/δ)) ((1+8/c)/allowance δ),?_⟩
  intro L hL
  obtain ⟨hL,h3⟩ := max_le_iff.mp hL
  obtain ⟨h4,h5⟩ := max_le_iff.mp hL
  refine ⟨he,hcp,min_le_left _ _,fun a b hab => hK (Nat.succ_lt_succ hab),
    (h1 0).trans_lt (hK (show 0 < 1 by decide)),fun j => hg (j+1),?_,hs,?_,?_,?_⟩
  · unfold loss
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · change H ≤ _
    linarith [(div_le_iff₀ hδ).mp h4]
  · change T ≤ _
    linarith [(div_le_iff₀ hδ).mp h5]
  · linarith [(div_le_iff₀ he).mp h3]

end
end LocalRefinement
end
