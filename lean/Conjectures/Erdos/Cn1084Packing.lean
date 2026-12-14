import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Metric

private theorem windowBound : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let R := fun m : ℕ => ((m : ℝ)^(1/(d : ℝ)) - 1)/2
    ∀ m : ℕ, 1 ≤ m → ∀ (A : Finset E), sep A → ∀ z : E,
      (A.filter (fun x => dist x z ≤ R m)).card ≤ m) := by
  classical
  intro d hd E sep R m hm A hA z
  let S := A.filter (fun x => dist x z ≤ R m)
  let B := fun x : E => ball x (1/2)
  let t := (m : ℝ)^(1/(d : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have hdis : Set.PairwiseDisjoint (↑S) B := by
    intro x hx y hy hxy
    have h := hA x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    apply Set.disjoint_left.mpr
    intro u hu hv
    have h₁ : dist u x < 1/2 := hu
    have h₂ : dist u y < 1/2 := hv
    linarith [dist_triangle_left x y u]
  have hsub : (⋃ x ∈ S, B x) ⊆ ball z (t * (1/2)) := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp hu
    have h : dist u x < 1/2 := hux
    have hz : dist x z ≤ (t-1)/2 := (Finset.mem_filter.mp hx).2
    exact mem_ball.mpr (by linarith [dist_triangle u x z])
  have hvol := measureReal_mono (μ := volume) hsub
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun x _ => measure_ball_lt_top.ne)] at hvol
  have hB (x : E) : volume.real (B x) = volume.real (B 0) :=
    Measure.addHaar_real_ball_center volume x _
  have ht' : t ^ d = (m : ℝ) := by
    unfold t
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have hbig : volume.real (ball z (t * (1/2))) = (m : ℝ) * volume.real (B 0) := by
    rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume z ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    change (t ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) * _ = _
    rw [finrank_euclideanSpace_fin, ht']
    rfl
  rw [hbig, Finset.sum_congr rfl (fun x _ => hB x), Finset.sum_const, nsmul_eq_mul] at hvol
  have hp : 0 < volume.real (B 0) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num : (0:ℝ) < 1/2)).ne'
      measure_ball_lt_top.ne
  exact_mod_cast le_of_mul_le_mul_right hvol hp

open scoped Classical in
private theorem mergeSeparated {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let P := fun A : Finset E => (A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)
    ∀ A B, sep A → sep B → ∃ C, sep C ∧ C.card = A.card + B.card ∧
      (P A).card + (P B).card ≤ (P C).card := by
  classical
  intro sep P A B ha hb
  obtain ⟨r,hr⟩ := ((A ×ˢ B).finite_toSet.image
    (fun p => dist p.1 p.2)).bddAbove
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ E (r+1)
  let T := B.image (fun y => v+y)
  have hfar (x) (hx : x ∈ A) (w) (hw : w ∈ T) : 1 ≤ dist x w := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    have h : dist x y ≤ r := hr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
    have ht := dist_triangle (v+y) x y
    rw [dist_comm (v+y) x, dist_eq_norm (v+y) y, add_sub_cancel_right] at ht
    linarith
  have hdis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    have h := hfar x hx x ht
    rw [dist_self] at h
    norm_num at h
  refine ⟨A ∪ T, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact ha _ hx _ hy hne
    · exact hfar _ hx _ hy
    · rw [dist_comm]; exact hfar _ hy _ hx
    · obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hy
      rw [dist_add_left]
      exact hb _ ha' _ hb' (fun h => hne (congrArg (v+·) h))
  · rw [Finset.card_union_of_disjoint hdis]
    unfold T
    rw [Finset.card_image_of_injective _ (add_right_injective v)]
  · let F := fun p : E × E => (v+p.1,v+p.2)
    have hi : Function.Injective F := by
      intro a b h
      exact Prod.ext (add_left_cancel (congrArg Prod.fst h))
        (add_left_cancel (congrArg Prod.snd h))
    have hd : Disjoint (P A) ((P B).image F) := by
      apply Finset.disjoint_left.mpr
      intro p hpa hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.disjoint_left.mp hdis
        (Finset.mem_product.mp (Finset.mem_filter.mp hpa).1).1
        (Finset.mem_image.mpr ⟨q.1,(Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1,rfl⟩)
    rw [← Finset.card_image_of_injective (P B) hi, ← Finset.card_union_of_disjoint hd]
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.product_subset_product
        Finset.subset_union_left Finset.subset_union_left (Finset.mem_filter.mp h).1,
        (Finset.mem_filter.mp h).2⟩
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp h₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx),
         Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)⟩, by simpa [F] using h₂⟩



theorem Conjectures.Erdos.Cn1084Packing : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
    let f := fun n : ℕ => sSup {k : ℕ | ∃ A : Finset E, A.card = n ∧ sep A ∧ e A = k}
    let β := sSup {b : ℝ | ∃ n : ℕ, 0 < n ∧ b = (f n : ℝ) / n}
    (∀ n, ∃ A : Finset E, A.card = n ∧ sep A ∧ e A = f n) ∧
    (∀ n m, f n + f m ≤ f (n+m)) ∧
    (∀ n, (f n : ℝ) ≤ β * n) ∧ 0 ≤ β ∧ β ≤ (3 : ℝ)^d) := by
  classical
  intro d hd E sep e f β
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := by unfold E; infer_instance
  have bound (A : Finset E) (ha : sep A) : e A ≤ A.card * 3^d := by
    have hdeg (x : E) : (A.filter (fun y => dist x y = 1)).card ≤ 3^d := by
      have h := windowBound d hd (3^d) (Nat.one_le_pow d 3 (by decide)) A ha x
      have he : (((3^d : ℕ) : ℝ) ^ (1/(d : ℝ)) - 1)/2 = 1 := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel (by positivity : (d:ℝ) ≠ 0),Real.rpow_one]
        norm_num
      refine le_trans (Finset.card_le_card ?_) h
      intro y hy
      obtain ⟨hy,hxy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy, by dsimp only; rw [he, dist_comm, hxy]⟩
    unfold e
    apply le_trans (Nat.div_le_self _ _)
    rw [Finset.card_filter, Finset.sum_product]
    calc
      _ ≤ ∑ _x ∈ A, 3^d := Finset.sum_le_sum fun x _ => by simpa only [Finset.card_filter] using hdeg x
      _ = _ := by simp
  let U := fun n : ℕ => {k : ℕ | ∃ A : Finset E, A.card = n ∧ sep A ∧ e A = k}
  have finite (n) : (U n).Finite := by
    apply (Set.finite_Iic (n * 3^d)).subset
    rintro k ⟨A,rfl,ha,rfl⟩
    exact bound A ha
  have hit (n : ℕ) : ∃ A : Finset E, A.card = n ∧ sep A := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp [sep]⟩
    | succ n ih =>
      obtain ⟨A,hc,ha⟩ := ih
      obtain ⟨C,hs,hc',_⟩ := mergeSeparated A {0} ha (by simp)
      exact ⟨C,by simpa [hc] using hc',hs⟩
  have best (n : ℕ) : ∃ A : Finset E, A.card = n ∧ sep A ∧ e A = f n := by
    obtain ⟨A,hc,ha⟩ := hit n
    have h : (U n).Nonempty := ⟨e A,A,hc,ha,rfl⟩
    exact h.csSup_mem (finite n)
  have hf (n) : f n ≤ n * 3^d := by
    obtain ⟨A,rfl,ha,h⟩ := best n
    rw [← h]
    exact bound A ha
  let V := {b : ℝ | ∃ n : ℕ, 0 < n ∧ b = (f n : ℝ) / n}
  have hv : (3 : ℝ)^d ∈ upperBounds V := by
    rintro b ⟨n,hn,rfl⟩
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    rw [mul_comm]
    exact_mod_cast hf n
  have hv' : BddAbove V := ⟨_,hv⟩
  have h1 : (f 1 : ℝ) / (1:ℕ) ∈ V := ⟨1,by decide,rfl⟩
  refine ⟨best, ?_, ?_, le_trans (by positivity) (le_csSup hv' h1), csSup_le ⟨_,h1⟩ hv⟩
  · intro n m
    obtain ⟨A,hc,ha,ea⟩ := best n
    obtain ⟨B,hd',hb,eb⟩ := best m
    obtain ⟨C,hs,cc,h⟩ := mergeSeparated A B ha hb
    have hmem : e C ∈ U (n+m) := ⟨C,by rw [cc,hc,hd'],hs,rfl⟩
    apply le_trans _ (le_csSup (finite _).bddAbove hmem)
    rw [← ea,← eb]
    exact le_trans Nat.div_add_div_le_add_div (Nat.div_le_div_right h)
  · intro n
    by_cases hn : 0 < n
    · exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp
        (le_csSup hv' (show (f n : ℝ) / n ∈ V from ⟨n,hn,rfl⟩))
    · have hn' : n = 0 := by omega
      have hz : f 0 = 0 := by simpa using hf 0
      simp [hn',hz]
