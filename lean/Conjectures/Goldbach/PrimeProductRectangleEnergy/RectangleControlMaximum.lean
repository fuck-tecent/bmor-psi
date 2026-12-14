import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlCrop

namespace RectangleControlMaximum
open Finset
open RectangleControlCrop (moment witnesses box)

def support (A B : Finset ℤ) : Finset ℤ :=
  (A ×ˢ B).image (fun v=>v.1+v.2)

def full (A B : Finset ℤ) : ℕ := moment A B (support A B)

def shift (B : Finset ℤ) (c : ℤ) : Finset ℤ := B.image (fun b => b+c)

theorem support_of_witness {A B : Finset ℤ} {s b : ℤ} (hb : b∈witnesses A B s) :
    s∈support A B := by
  obtain ⟨hB,hA⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_image.mpr ⟨(s-b,b),Finset.mem_product.mpr ⟨hA,hB⟩,by simp⟩

theorem moment_le_full (A B S : Finset ℤ) : moment A B S≤full A B := by
  have h : moment A B S=moment A B (S∩support A B) := by
    symm
    unfold moment
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro x hx hnx
    have h0 : witnesses A B x=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨b,hb⟩
      exact hnx (Finset.mem_inter.mpr ⟨hx,support_of_witness hb⟩)
    simp [h0]
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by simp)

theorem witness_bound (A B : Finset ℤ) (s : ℤ) :
    (witnesses A B s).card ≤ min A.card B.card := by
  apply le_min
  · apply Finset.card_le_card_of_injOn (fun b : ℤ => s-b)
    · intro b hb
      exact (Finset.mem_filter.mp hb).2
    · intro b _ c _ e
      change s-b=s-c at e
      omega
  · exact Finset.card_le_card (Finset.filter_subset _ _)

theorem total (A B : Finset ℤ) :
    (∑ s∈support A B,(witnesses A B s).card) = A.card*B.card := by
  let edge := A ×ˢ B
  have h := Finset.sum_fiberwise_of_maps_to
    (fun v hv => Finset.mem_image.mpr ⟨v,hv,rfl⟩ :
      ∀ v∈edge,v.1+v.2∈support A B) (fun _ => (1:ℕ))
  have h0 (s : ℤ) :
      (edge.filter (fun v => v.1+v.2=s)).card=(witnesses A B s).card := by
    apply Finset.card_bij (fun v _ => v.2)
    · intro v hv
      obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
      obtain ⟨hA,hB⟩ := Finset.mem_product.mp hv
      refine Finset.mem_filter.mpr ⟨hB,?_⟩
      exact (show s-v.2=v.1 by omega) ▸ hA
    · intro v hv w hw e
      have h1 := (Finset.mem_filter.mp hv).2
      have h2 := (Finset.mem_filter.mp hw).2
      exact Prod.ext (by omega) e
    · intro b hb
      obtain ⟨hB,hA⟩ := Finset.mem_filter.mp hb
      exact ⟨(s-b,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA,hB⟩,by simp⟩,rfl⟩
  simpa [h0,edge,support] using h

theorem full_bound (A B : Finset ℤ) :
    full A B ≤ A.card*B.card*(min A.card B.card)^2 := by
  calc
    full A B ≤ ∑ s∈support A B,(witnesses A B s).card*(min A.card B.card)^2 := by
      apply Finset.sum_le_sum
      intro s _
      calc
        ((witnesses A B s).card)^3 = (witnesses A B s).card*((witnesses A B s).card)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (witness_bound A B s) 2)
    _ = _ := by rw [← Finset.sum_mul,total]

theorem witness_shift (A B : Finset ℤ) (s c : ℤ) :
    witnesses A (shift B c) (s+c) = shift (witnesses A B s) c := by
  ext b
  constructor
  · intro hb
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,by simpa using ha⟩,rfl⟩
  · rintro hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hz,hA⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩,by simpa using hA⟩

theorem support_shift (A B : Finset ℤ) (c : ℤ) :
    support A (shift B c) = shift (support A B) c := by
  ext s
  constructor
  · intro hs
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨a+z,Finset.mem_image.mpr ⟨(a,z),Finset.mem_product.mpr ⟨ha,hz⟩,rfl⟩,
      (add_assoc a z c)⟩
  · intro hs
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    exact Finset.mem_image.mpr ⟨(a,b+c),Finset.mem_product.mpr ⟨ha,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩,
      (add_assoc a b c).symm⟩

theorem shift_card (B : Finset ℤ) (c : ℤ) : (shift B c).card = B.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem full_shift (A B : Finset ℤ) (c : ℤ) : full A (shift B c) = full A B := by
  unfold full
  rw [support_shift]
  unfold moment shift
  rw [Finset.sum_image (by intro _ _ _ _ h; exact add_right_cancel h)]
  apply Finset.sum_congr rfl
  intro s _
  change (witnesses A (shift B c) (s+c)).card^3 = _
  rw [witness_shift,shift_card]

def tests (K : ℕ) : Finset (Finset ℤ) := (Finset.Ico 0 (K:ℤ)).powerset

theorem tests_nonempty (K : ℕ) : (tests K).Nonempty := ⟨∅,Finset.mem_powerset.mpr (empty_subset _)⟩

noncomputable def score (A B : Finset ℤ) : ℝ := (full A B:ℝ)/(B.card:ℝ)^2

noncomputable def control (K : ℕ) (A : Finset ℤ) : ℝ :=
  ((tests K).image (score A)).max' ((tests_nonempty K).image _)

theorem witness_test (K : ℕ) (A : Finset ℤ) :
    ∃ J∈tests K, score A J=control K A := by
  unfold control
  exact Finset.mem_image.mp (Finset.max'_mem _ _)

theorem score_le (K : ℕ) (A J : Finset ℤ) (hJ : J∈tests K) : score A J≤control K A := by
  unfold control
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨J,hJ,rfl⟩)

theorem score_upper (A B : Finset ℤ) : score A B≤(A.card:ℝ)^2 := by
  by_cases h0 : B.card = 0
  · simp [score,h0]
  have hb : 0 < (B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  apply (div_le_iff₀ (by positivity : 0<(B.card:ℝ)^2)).mpr
  have h : (full A B:ℝ)≤(A.card:ℝ)*B.card*(min A.card B.card:ℝ)^2 := by exact_mod_cast full_bound A B
  rcases le_total A.card B.card with e|e
  · have e' : (A.card:ℝ)≤B.card := by exact_mod_cast e
    rw [min_eq_left e'] at h
    calc
      _ ≤ _ := h
      _ ≤ (B.card:ℝ)*B.card*(A.card:ℝ)^2 := by gcongr
      _ = _ := by ring
  · have e' : (B.card:ℝ)≤A.card := by exact_mod_cast e
    rw [min_eq_right e'] at h
    calc
      _ ≤ _ := h
      _ ≤ (A.card:ℝ)*A.card*(B.card:ℝ)^2 := by gcongr
      _ = _ := by ring

theorem score_singleton (A : Finset ℤ) : score A {0} = A.card := by
  have h : support A ({0}:Finset ℤ) = A := by ext a; simp [support]
  have hc (s : ℤ) (hs : s∈A) :
      witnesses A ({0}:Finset ℤ) s = {0} := by
    ext b
    simp [witnesses]
    exact fun h => by simpa [h] using hs
  have hsNat : full A {0}=A.card := by
    unfold full moment
    rw [h]
    calc
      _ = ∑ _s∈A,(1:ℕ) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [hc s hs]
        simp
      _ = _ := by simp
  simp [score,hsNat]

theorem control_bounds {K : ℕ} (hK : 0<K) (A : Finset ℤ) :
    (A.card:ℝ)≤control K A ∧ control K A≤(A.card:ℝ)^2 := by
  constructor
  · rw [← score_singleton A]
    exact score_le K A {0} (by simp [tests,hK])
  · obtain ⟨J,_,e⟩ := witness_test K A
    exact e ▸ score_upper A J

theorem control_nonneg {K : ℕ} (hK : 0<K) (A : Finset ℤ) : 0≤control K A :=
  (Nat.cast_nonneg _).trans (control_bounds hK A).1

theorem box_normalized {K : ℕ} (hK : 0<K) (B : Finset ℤ) (j : ℤ) :
    shift (box B (K:ℤ) j) (-((K:ℤ)*j)) ∈ tests K := by
  apply Finset.mem_powerset.mpr
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
  have hj := (Finset.mem_filter.mp hz).2
  have h0 := Int.emod_add_mul_ediv z (K:ℤ)
  rw [hj] at h0
  have he : z + -((K:ℤ)*j) = z % (K:ℤ) := by linarith
  rw [he,Finset.mem_Ico]
  have kpos : 0<(K:ℤ) := by exact_mod_cast hK
  exact ⟨Int.emod_nonneg _ kpos.ne',Int.emod_lt_of_pos _ kpos⟩

theorem full_le_score (K : ℕ) (A B : Finset ℤ) (hB : B∈tests K) :
    (full A B:ℝ)≤control K A*(B.card:ℝ)^2 := by
  by_cases he : B=∅
  · simp [he,full,moment,support]
  have hp : 0<(B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  exact (div_le_iff₀ (by positivity : 0<(B.card:ℝ)^2)).mp (score_le K A B hB)

theorem uniform_bound {K : ℕ} (hK : 0<K) (A B S : Finset ℤ)
    (hA : ∀ x∈A,∀ y∈A,y-x<(K:ℤ)) :
    (moment A B S:ℝ)≤4*control K A*(B.card:ℝ)^2 := by
  let J := B.image (fun b => b/(K:ℤ))
  have cpos := control_nonneg hK A
  have hk : 0<(K:ℤ) := by exact_mod_cast hK
  have hsplit : moment A B S ≤ 4*∑ j∈J, moment A (box B (K:ℤ) j) S := by
    calc
      _ ≤ ∑ s∈S,4*∑ j∈J, (witnesses A (box B (K:ℤ) j) s).card^3 :=
        Finset.sum_le_sum (fun s _ => RectangleControlCrop.local_cubic A B _ s hk hA)
      _ = _ := by
        simp only [moment,Finset.mul_sum]
        exact Finset.sum_comm
  have hsum : (∑ j∈J, ((box B (K:ℤ) j).card:ℝ)^2)≤(B.card:ℝ)^2 := by
    have hbox (j : ℤ) : ((box B (K:ℤ) j).card:ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hc : (∑ j∈J, ((box B (K:ℤ) j).card:ℝ)) = (B.card:ℝ) := by
      exact_mod_cast RectangleControlCrop.sum_box_cards B (K:ℤ)
    calc
      _ ≤ ∑ j∈J, ((box B (K:ℤ) j).card:ℝ)*B.card := by
        apply Finset.sum_le_sum
        intro j _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hbox j) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul,hc,pow_two]
  calc
    _ ≤ 4*∑ j∈J, (moment A (box B (K:ℤ) j) S:ℝ) := by exact_mod_cast hsplit
    _ ≤ 4*∑ j∈J, control K A*((box B (K:ℤ) j).card:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j _
      have hh := full_le_score K A _ (box_normalized hK B j)
      rw [full_shift,shift_card] at hh
      exact (by exact_mod_cast moment_le_full A (box B (K:ℤ) j) S :
        (moment A (box B (K:ℤ) j) S:ℝ)≤full A (box B (K:ℤ) j)).trans hh
    _ = (4*control K A)*∑ j∈J,((box B (K:ℤ) j).card:ℝ)^2 := by rw [←Finset.mul_sum,←mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)


theorem full_mono {A A' : Finset ℤ} (h : A⊆A') (B : Finset ℤ) : full A B ≤ full A' B := by
  have hh : support A B ⊆ support A' B := by
    intro s hs
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hs
    obtain ⟨hvA,hvB⟩ := Finset.mem_product.mp hv
    exact Finset.mem_image.mpr ⟨v,Finset.mem_product.mpr ⟨h hvA,hvB⟩,e⟩
  calc
    _ ≤ moment A' B (support A B) := by
      apply Finset.sum_le_sum
      intro s _
      apply Nat.pow_le_pow_left
      apply Finset.card_le_card
      intro b hb
      obtain ⟨hB,hA⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hB,h hA⟩
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hh (by simp)

theorem control_mono (K : ℕ) {A A' : Finset ℤ} (h : A⊆A') : control K A ≤ control K A' := by
  obtain ⟨J,hJ,he⟩ := witness_test K A
  rw [←he]
  refine le_trans ?_ (score_le K A' J hJ)
  unfold score
  exact div_le_div_of_nonneg_right (by exact_mod_cast full_mono h J) (sq_nonneg _)

end RectangleControlMaximum
