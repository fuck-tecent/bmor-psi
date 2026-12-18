import Conjectures.Erdos.P100.Part011

section
namespace OAI
section
namespace Erdos3
open AddChar Finset
open scoped BigOperators
namespace CyclicBohr
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def character (r : ZMod N) : AddChar (ZMod N) ℂ :=
  AddChar.zmodAddEquiv r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma character_zero (r : ZMod N) : character r 0 = 1 := by
  exact AddChar.map_zero_eq_one _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma character_add (r x y : ZMod N) :
    character r (x + y) = character r x * character r y := by
  exact AddChar.map_add_eq_mul _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_character (r x : ZMod N) : ‖character r x‖ = 1 := by
  simp [character]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma character_comm (r x : ZMod N) : character r x = character x r := by
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  change (↑(AddChar.zmod N (r : ZMod N) (x : ZMod N)) : ℂ) =
    ↑(AddChar.zmod N (x : ZMod N) (r : ZMod N))
  rw [AddChar.zmod_intCast, AddChar.zmod_intCast]
  congr 1
  ring_nf
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma character_zero_index (x : ZMod N) : character 0 x = 1 := by
  rw [character_comm, character_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_one_sub_mul_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖1 - a * b‖ ≤ ‖1 - a‖ + ‖1 - b‖ := by
  calc
    ‖1 - a * b‖ = ‖(1 - a) + a * (1 - b)‖ := by ring_nf
    _ ≤ ‖1 - a‖ + ‖a * (1 - b)‖ := norm_add_le _ _
    _ ≤ ‖1 - a‖ + ‖1 - b‖ := by
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Set (N : ℕ) [NeZero N] where
  frequencies : Finset (ZMod N)
  radius : ℝ
  radius_nonneg : 0 ≤ radius
namespace Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carrier (B : Set N) : Finset (ZMod N) :=
  Finset.univ.filter fun x ↦
    ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev instMembershipZMod : Membership (ZMod N) (Set N) := ⟨fun B x ↦ x ∈ B.carrier⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_carrier {B : Set N} {x : ZMod N} :
    x ∈ B.carrier ↔
      ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius := by
  simp [carrier]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_iff {B : Set N} {x : ZMod N} : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    x ∈ B ↔ ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
  mem_carrier
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rank (B : Set N) : ℕ := B.frequencies.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dilate (ρ : ℝ) (B : Set N) : Set N where
  frequencies := B.frequencies
  radius := |ρ| * B.radius
  radius_nonneg := mul_nonneg (abs_nonneg _) B.radius_nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) : Set N where
  frequencies := Γ
  radius := ρ
  radius_nonneg := hρ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def meet (B C : Set N) : Set N where
  frequencies := B.frequencies ∪ C.frequencies
  radius := min B.radius C.radius
  radius_nonneg := le_min B.radius_nonneg C.radius_nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma frequencies_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).frequencies = Γ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).radius = ρ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rank_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).rank = Γ.card := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma frequencies_meet (B C : Set N) :
    (B.meet C).frequencies = B.frequencies ∪ C.frequencies := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_meet (B C : Set N) :
    (B.meet C).radius = min B.radius C.radius := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rank_meet_le (B C : Set N) : (B.meet C).rank ≤ B.rank + C.rank := by
  exact Finset.card_union_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma frequencies_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).frequencies = B.frequencies := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).radius = |ρ| * B.radius := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rank_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).rank = B.rank := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero_mem (B : Set N) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); (0 : ZMod N) ∈ B := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  rw [mem_iff]
  intro r hr
  simp [OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, B.radius_nonneg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma carrier_nonempty (B : Set N) : B.carrier.Nonempty :=
  ⟨0, B.zero_mem⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_pos (B : Set N) : 0 < B.carrier.card :=
  Finset.card_pos.mpr B.carrier_nonempty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma neg_mem_iff (B : Set N) (x : ZMod N) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); -x ∈ B ↔ x ∈ B := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  rw [mem_iff, mem_iff]
  have hnorm (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
    simpa [OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using (RCLike.norm_conj (1 - z))
  constructor
  · intro h r hr
    have hr' := h r hr
    rw [AddChar.map_neg_eq_conj, hnorm] at hr'
    exact hr'
  · intro h r hr
    rw [AddChar.map_neg_eq_conj, hnorm]
    exact h r hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma add_mem_of_mem {B₁ B₂ B₃ : Set N}
    (hfreq₁ : B₃.frequencies ⊆ B₁.frequencies)
    (hfreq₂ : B₃.frequencies ⊆ B₂.frequencies)
    (hradius : B₁.radius + B₂.radius ≤ B₃.radius)
    {x y : ZMod N} (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ B₁) (hy : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); y ∈ B₂) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x + y ∈ B₃ := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  rw [mem_iff] at hx hy ⊢
  intro r hr
  calc
    ‖1 - character r (x + y)‖ =
        ‖1 - character r x * character r y‖ := by rw [character_add]
    _ ≤ ‖1 - character r x‖ + ‖1 - character r y‖ :=
      norm_one_sub_mul_of_norm_le_one (by rw [norm_character])
    _ ≤ B₁.radius + B₂.radius := add_le_add (hx r (hfreq₁ hr)) (hy r (hfreq₂ hr))
    _ ≤ B₃.radius := hradius
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma add_mem_dilate {B : Set N} {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    {x y : ZMod N} (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ B.dilate ρ) (hy : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); y ∈ B.dilate σ) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    x + y ∈ B.dilate (ρ + σ) := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  apply add_mem_of_mem (B₁ := B.dilate ρ) (B₂ := B.dilate σ)
      (B₃ := B.dilate (ρ + σ))
  · simp [OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  · simp [OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  · simp [OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, abs_of_nonneg hρ, abs_of_nonneg hσ, abs_of_nonneg (add_nonneg hρ hσ), add_mul]
  · exact hx
  · exact hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub_mem_dilate {B : Set N} {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    {x y : ZMod N} (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ B.dilate ρ) (hy : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); y ∈ B.dilate σ) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    x - y ∈ B.dilate (ρ + σ) := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  rw [sub_eq_add_neg]
  apply add_mem_dilate hρ hσ hx
  exact (B.dilate σ).neg_mem_iff y |>.2 hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma carrier_mono {B₁ B₂ : Set N} (hfreq : B₂.frequencies ⊆ B₁.frequencies)
    (hradius : B₁.radius ≤ B₂.radius) : B₁.carrier ⊆ B₂.carrier := by
  intro x hx
  rw [mem_carrier] at hx ⊢
  intro r hr
  exact (hx r (hfreq hr)).trans hradius
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma carrier_meet_subset_left (B C : Set N) : (B.meet C).carrier ⊆ B.carrier := by
  apply carrier_mono
  · exact Finset.subset_union_left
  · exact min_le_left _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma carrier_meet_subset_right (B C : Set N) : (B.meet C).carrier ⊆ C.carrier := by
  apply carrier_mono
  · exact Finset.subset_union_right
  · exact min_le_right _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dilate_mono (B : Set N) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) :
    (B.dilate ρ).carrier ⊆ (B.dilate σ).carrier := by
  apply carrier_mono
  · simp [OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  · have hσ : 0 ≤ σ := hρ.trans hρσ
    simp only [radius_dilate, ge_iff_le]
    rw [abs_of_nonneg hρ, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_right hρσ B.radius_nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dilate_one (B : Set N) : B.dilate 1 = B := by
  cases B
  simp [OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, dilate]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dilate_dilate (B : Set N) (s t : ℝ) :
    (B.dilate s).dilate t = B.dilate (t * s) := by
  cases B
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, dilate, abs_mul, mul_assoc]
end Set
end CyclicBohr
end Erdos3
end
section
namespace Erdos3
open AddChar Finset
open scoped BigOperators
namespace CyclicBohr
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_sub_le_abs_arg_sub_of_norm_eq_one {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ≤ |z.arg - w.arg| := by
  have hzexp : Complex.exp (z.arg * Complex.I) = z := by
    calc
      Complex.exp (z.arg * Complex.I) =
          ‖z‖ * Complex.exp (z.arg * Complex.I) := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hz]
      _ = z := Complex.norm_mul_exp_arg_mul_I z
  have hwexp : Complex.exp (w.arg * Complex.I) = w := by
    calc
      Complex.exp (w.arg * Complex.I) =
          ‖w‖ * Complex.exp (w.arg * Complex.I) := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hw]
      _ = w := Complex.norm_mul_exp_arg_mul_I w
  calc
    ‖z - w‖ =
        ‖Complex.exp (z.arg * Complex.I) - Complex.exp (w.arg * Complex.I)‖ := by
      rw [hzexp, hwexp]
    _ =
        ‖Complex.exp (w.arg * Complex.I) *
          (Complex.exp ((z.arg - w.arg) * Complex.I) - 1)‖ := by
      congr 1
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      ring
    _ = ‖Complex.exp ((z.arg - w.arg) * Complex.I) - 1‖ := by
      rw [norm_mul, Complex.norm_exp]
      simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
    _ ≤ |z.arg - w.arg| := by
      simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, mul_comm, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := z.arg - w.arg))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_one_sub_character_sub (r x y : ZMod N) :
    ‖1 - character r (x - y)‖ = ‖character r x - character r y‖ := by
  have hy : character r y ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_character]; norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.norm_character])
  rw [AddChar.map_sub_eq_div, one_sub_div hy, norm_div, norm_character]
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.norm_character, norm_sub_rev]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_arg_character_le_two_radius (B : Set N) {x r : ZMod N}
    (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ B) (hr : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); r ∈ B.frequencies) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    |(character r x).arg| ≤ 2 * B.radius := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  have hnorm := Set.mem_iff.mp hx r hr
  have hangle := Complex.angle_le_mul_norm_sub
    (norm_character r x) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.norm_character] : ‖(1 : ℂ)‖ = 1)
  calc
    |(character r x).arg| = InnerProductGeometry.angle (character r x) 1 :=
      (Complex.angle_one_right (norm_ne_zero_iff.mp (by
        rw [norm_character]
        norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.norm_character]))).symm
    _ ≤ Real.pi / 2 * ‖character r x - 1‖ := hangle
    _ = Real.pi / 2 * ‖1 - character r x‖ := by rw [norm_sub_rev]
    _ ≤ Real.pi / 2 * B.radius :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ 2 * B.radius := by
      apply mul_le_mul_of_nonneg_right _ B.radius_nonneg
      linarith [Real.pi_lt_four]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localScaledArg (B : Set N) (z : ℂ) : ℝ :=
  2 * (z.arg + 2 * B.radius) / B.radius
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma localScaledArg_nonneg (B : Set N) {x r : ZMod N}
    (hB : 0 < B.radius) (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ B) (hr : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); r ∈ B.frequencies) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    0 ≤ localScaledArg B (character r x) := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  have harg := abs_arg_character_le_two_radius B hx hr
  rw [abs_le] at harg
  unfold localScaledArg
  have hsum : 0 ≤ (character r x).arg + 2 * B.radius := by linarith [harg.1]
  exact div_nonneg (mul_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) hsum) hB.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma localScaledArg_le_eight (B : Set N) {x r : ZMod N}
    (hB : 0 < B.radius) (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ B) (hr : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); r ∈ B.frequencies) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    localScaledArg B (character r x) ≤ 8 := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  have harg := abs_arg_character_le_two_radius B hx hr
  rw [abs_le] at harg
  unfold localScaledArg
  rw [div_le_iff₀ hB]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localArgBin (B : Set N) (hB : 0 < B.radius)
    (x : ↥B.carrier) (r : ↥B.frequencies) : Fin 9 :=
  ⟨⌊localScaledArg B (character r.1 x.1)⌋₊, by
    rw [Nat.floor_lt' (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (9 : ℕ) ≠ 0)]
    exact (localScaledArg_le_eight B hB x.2 r.2).trans_lt (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localArgumentCode (B : Set N) (hB : 0 < B.radius)
    (x : ↥B.carrier) : (r : ↥B.frequencies) → Fin 9 :=
  fun r ↦ localArgBin B hB x r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_localArgumentCodeSpace (B : Set N) :
    Fintype.card ((r : ↥B.frequencies) → Fin 9) = 9 ^ B.rank := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Set.rank]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_localScaledArg_sub_lt_one_of_localArgBin_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    {r : ↥B.frequencies}
    (hbin : localArgBin B hB x r = localArgBin B hB y r) :
    |localScaledArg B (character r.1 x.1) -
      localScaledArg B (character r.1 y.1)| < 1 := by
  have hfloor :
      ⌊localScaledArg B (character r.1 x.1)⌋₊ =
        ⌊localScaledArg B (character r.1 y.1)⌋₊ :=
    congrArg Fin.val hbin
  have hfloorR :
      (⌊localScaledArg B (character r.1 x.1)⌋₊ : ℝ) =
        ⌊localScaledArg B (character r.1 y.1)⌋₊ := by
    exact_mod_cast hfloor
  have hxlow :
      (⌊localScaledArg B (character r.1 x.1)⌋₊ : ℝ) ≤
        localScaledArg B (character r.1 x.1) :=
    Nat.floor_le (localScaledArg_nonneg B hB x.2 r.2)
  have hylow :
      (⌊localScaledArg B (character r.1 y.1)⌋₊ : ℝ) ≤
        localScaledArg B (character r.1 y.1) :=
    Nat.floor_le (localScaledArg_nonneg B hB y.2 r.2)
  have hxup := Nat.lt_floor_add_one
    (localScaledArg B (character r.1 x.1))
  have hyup := Nat.lt_floor_add_one
    (localScaledArg B (character r.1 y.1))
  rw [abs_lt]
  constructor <;> nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_arg_sub_lt_half_radius_of_localArgBin_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    {r : ↥B.frequencies}
    (hbin : localArgBin B hB x r = localArgBin B hB y r) :
    |(character r.1 x.1).arg - (character r.1 y.1).arg| < B.radius / 2 := by
  have h := abs_localScaledArg_sub_lt_one_of_localArgBin_eq B hB hbin
  have hscale :
      |localScaledArg B (character r.1 x.1) -
        localScaledArg B (character r.1 y.1)| =
      2 * |(character r.1 x.1).arg - (character r.1 y.1).arg| / B.radius := by
    have heq :
        localScaledArg B (character r.1 x.1) -
          localScaledArg B (character r.1 y.1) =
        2 * ((character r.1 x.1).arg - (character r.1 y.1).arg) /
          B.radius := by
      unfold localScaledArg
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos hB]
    norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  rw [hscale] at h
  rw [div_lt_iff₀ hB] at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub_mem_half_dilate_of_localArgumentCode_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    (hcode : localArgumentCode B hB x = localArgumentCode B hB y) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    x.1 - y.1 ∈ B.dilate (1 / 2 : ℝ) := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  rw [Set.mem_iff]
  intro r hr
  have hbin : localArgBin B hB x ⟨r, hr⟩ =
      localArgBin B hB y ⟨r, hr⟩ := congrFun hcode ⟨r, hr⟩
  calc
    ‖1 - character r (x.1 - y.1)‖ =
        ‖character r x.1 - character r y.1‖ :=
      norm_one_sub_character_sub r x.1 y.1
    _ ≤ |(character r x.1).arg - (character r y.1).arg| :=
      norm_sub_le_abs_arg_sub_of_norm_eq_one
        (norm_character r x.1) (norm_character r y.1)
    _ ≤ B.radius / 2 :=
      (abs_arg_sub_lt_half_radius_of_localArgBin_eq B hB hbin).le
    _ = (B.dilate (1 / 2 : ℝ)).radius := by
      simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.norm_character, div_eq_mul_inv, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_carrier_le_nine_pow_rank_mul_card_half
    (B : Set N) (hB : 0 < B.radius) :
    B.carrier.card ≤ 9 ^ B.rank * (B.dilate (1 / 2 : ℝ)).carrier.card := by
  let Q := (r : ↥B.frequencies) → Fin 9
  let code : ↥B.carrier → Q := localArgumentCode B hB
  have hQ : Fintype.card Q = 9 ^ B.rank := by
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.card_localArgumentCodeSpace, Q] using card_localArgumentCodeSpace B
  have hmain : Fintype.card ↥B.carrier ≤
      Fintype.card Q * (B.dilate (1 / 2 : ℝ)).carrier.card := by
    by_contra hbound
    rw [not_le] at hbound
    obtain ⟨q, hq⟩ :=
      Fintype.exists_lt_card_fiber_of_mul_lt_card (f := code) hbound
    let S : Finset ↥B.carrier := Finset.univ.filter fun x ↦ code x = q
    have hScard : (B.dilate (1 / 2 : ℝ)).carrier.card < S.card := by
      simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.card_localArgumentCodeSpace, S] using hq
    have hSnonempty : S.Nonempty := Finset.card_pos.mp
      (lt_of_le_of_lt (Nat.zero_le _) hScard)
    obtain ⟨x₀, hx₀⟩ := hSnonempty
    let e : ↥B.carrier ↪ ZMod N :=
      ⟨fun x ↦ x.1 - x₀.1, by
        intro x y hxy
        apply Subtype.ext
        exact (Equiv.subRight x₀.1).injective hxy⟩
    have hmap : S.map e ⊆ (B.dilate (1 / 2 : ℝ)).carrier := by
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨x, hxS, rfl⟩ := hz
      have hcodex : code x = q := by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.card_localArgumentCodeSpace, S] using hxS
      have hcodex₀ : code x₀ = q := by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.card_localArgumentCodeSpace, S] using hx₀
      exact sub_mem_half_dilate_of_localArgumentCode_eq B hB
        (hcodex.trans hcodex₀.symm)
    have hle : S.card ≤ (B.dilate (1 / 2 : ℝ)).carrier.card := by
      calc
        S.card = (S.map e).card := (Finset.card_map e).symm
        _ ≤ (B.dilate (1 / 2 : ℝ)).carrier.card := Finset.card_le_card hmap
    omega
  rw [hQ] at hmain
  have hcardcoe : Fintype.card ↥B.carrier = B.carrier.card :=
    Fintype.card_coe B.carrier
  rw [hcardcoe] at hmain
  exact hmain
end CyclicBohr
end Erdos3
end
section
namespace Erdos3.CyclicBohr.Set
open scoped BigOperators
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_one_sub_prod_le_sum {ι : Type*}
    (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖1 - ∏ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖1 - f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (norm_one_sub_mul_of_norm_le_one (hf a (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]))).trans
        (add_le_add le_rfl (ih fun i hi ↦ hf i (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hi])))
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3.CyclicBohr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma character_eq_one_mul {N : ℕ} [NeZero N] (r x : ZMod N) :
    character r x = character 1 (r * x) := by
  change (↑(AddChar.zmod N r x) : ℂ) = ↑(AddChar.zmod N 1 (r * x))
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, AddChar.zmod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_one_sub_character_intCast {N : ℕ} [NeZero N] (t : ℤ) :
    ‖1 - character 1 (t : ZMod N)‖ ≤ 8 * |(t : ℝ)| / N := by
  change ‖1 - (↑(AddChar.zmod N 1 (t : ZMod N)) : ℂ)‖ ≤ _
  rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]]
  rw [AddChar.zmod_intCast, Circle.coe_exp, norm_sub_rev]
  simp only [Int.cast_one, one_mul]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hnorm : ‖Complex.exp ((2 * Real.pi * ((t : ℝ) / N) : ℝ) *
      Complex.I) - 1‖ ≤ |2 * Real.pi * ((t : ℝ) / N)| := by
    simpa only [mul_comm, Real.norm_eq_abs]
      using (Real.norm_exp_I_mul_ofReal_sub_one_le
        (x := 2 * Real.pi * ((t : ℝ) / N)))
  refine hnorm.trans ?_
  rw [← mul_div_assoc, abs_div, abs_mul, abs_mul, abs_of_pos hN,
    abs_of_pos Real.pi_pos, abs_of_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : ℝ) < 2)]
  gcongr
  linarith [Real.pi_le_four]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_one_sub_character_le_of_mul_eq_intCast {N : ℕ} [NeZero N]
    (r x : ZMod N) (t : ℤ) (h : r * x = (t : ZMod N)) :
    ‖1 - character r x‖ ≤ 8 * |(t : ℝ)| / N := by
  rw [character_eq_one_mul, h]
  exact norm_one_sub_character_intCast t
end Erdos3.CyclicBohr
end
section
namespace Erdos3.CyclicBohr
open Finset
open scoped BigOperators
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_two_le_nine_pow_three_rank_mul_card_quarter (B : Set N) (hB : 0 < B.radius) :
    (B.dilate 2).carrier.card ≤ 9 ^ (3 * B.rank) * (B.dilate (1 / 4)).carrier.card := by
  have h₂ := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate 2)
    (show 0 < (B.dilate 2).radius by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_dilate, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using mul_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_dilate, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : ℝ) < 2) hB)
  have h₁ := card_carrier_le_nine_pow_rank_mul_card_half B hB
  have hh := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate (1 / 2))
    (show 0 < (B.dilate (1 / 2)).radius by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_dilate, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using mul_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_dilate, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : ℝ) < 1 / 2) hB)
  simp only [Set.rank_dilate, Set.dilate_dilate] at h₂ hh
  norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_dilate, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] at h₂ hh
  calc
    _ ≤ 9 ^ B.rank * B.carrier.card := h₂
    _ ≤ 9 ^ B.rank * (9 ^ B.rank * (B.dilate (1 / 2)).carrier.card) := Nat.mul_le_mul_left _ h₁
    _ ≤ 9 ^ B.rank * (9 ^ B.rank * (9 ^ B.rank * (B.dilate (1 / 4)).carrier.card)) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
      congr 2
      omega
end Erdos3.CyclicBohr
end
section
namespace Erdos3.CyclicBohr
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le_dyadic_dilate (B : Set N) (hB : 0 < B.radius) (k : ℕ) :
    B.carrier.card ≤ 9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := by
  induction k with
  | zero => simp [OAI.Erdos3.CyclicBohr.Set.dilate_dilate, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  | succ k ih =>
    have hpos : 0 < (B.dilate ((1 / 2 : ℝ) ^ k)).radius := by
      simp only [Set.radius_dilate, abs_of_nonneg (pow_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_dilate, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) _)]
      positivity
    have hh := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate ((1 / 2 : ℝ) ^ k)) hpos
    have heq : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ, mul_comm]
    simp only [Set.rank_dilate, Set.dilate_dilate, heq] at hh
    calc
      _ ≤ 9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := ih
      _ ≤ 9 ^ (k * B.rank) *
          (9 ^ B.rank * (B.dilate ((1 / 2 : ℝ) ^ (k + 1))).carrier.card) := Nat.mul_le_mul_left _ hh
      _ = _ := by simp only [Nat.add_mul, Nat.one_mul, pow_add, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relative_card_lower_bound (B : Set N) (hB : 0 < B.radius)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (r / 2) ^ (4 * B.rank) * (B.carrier.card : ℝ) ≤ (B.dilate r).carrier.card := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hr hr1
    (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : ℝ) < 1 / 2) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (1 / 2 : ℝ) < 1)
  let k := n + 1
  have hk : (1 / 2 : ℝ) ^ k ≤ r := hn.le
  have hhalf : r / 2 ≤ (1 / 2 : ℝ) ^ k := by
    dsimp [k]
    rw [pow_succ]
    nlinarith
  have hd := card_le_dyadic_dilate B hB k
  have hdR : (B.carrier.card : ℝ) ≤
      (9 : ℝ) ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := by exact_mod_cast hd
  have hcoef : ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) * 9 ^ (k * B.rank) ≤ 1 := by
    calc
      _ = ((1 / 2 : ℝ) ^ 4) ^ (k * B.rank) * 9 ^ (k * B.rank) := by
        congr 1
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ = ((1 / 2 : ℝ) ^ 4 * 9) ^ (k * B.rank) := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  calc
    _ ≤ ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) * B.carrier.card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf _) (Nat.cast_nonneg _)
    _ ≤ ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) *
        (9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card) :=
      mul_le_mul_of_nonneg_left hdR (by positivity)
    _ ≤ 1 * ((B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ ≤ (B.dilate r).carrier.card := by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card (B.dilate_mono (pow_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) _) hk)
end Erdos3.CyclicBohr
end
section
namespace Erdos3.CyclicBohr.Set
end Erdos3.CyclicBohr.Set
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators ComplexConjugate ENNReal Real
open Finset Function MeasureTheory Set
namespace Erdos3.CircleFourier
noncomputable section
end
end Erdos3.CircleFourier
end
section
namespace Erdos3.CircleFourier
open scoped Real NNReal
end Erdos3.CircleFourier
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
end Erdos3
end
section
namespace Erdos3
open CircleFourier
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
end Erdos3
end
section
namespace Erdos3
open CircleFourier
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open Module
open scoped BigOperators NNReal
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped TensorProduct
namespace VectorPolynomial
variable {σ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
end VectorPolynomial
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
end Erdos3
end
section
namespace Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
variable {σ V : Type*} [AddCommGroup V] [Module ℚ V]
end Erdos3.VectorPolynomial
end
section
namespace Erdos3.VectorPolynomial
open Module
open scoped TensorProduct
variable {σ ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
end Erdos3.VectorPolynomial
end
section
namespace Erdos3.VectorPolynomial
variable {σ ι R S V : Type*} [CommRing R] [CommRing S] [AddCommGroup V] [Module R V]
end Erdos3.VectorPolynomial
end
section
namespace Erdos3.VectorPolynomial
open scoped TensorProduct
variable {σ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
end Erdos3.VectorPolynomial
end
section
namespace Erdos3.VectorPolynomial
variable {σ R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
end Erdos3.VectorPolynomial
end
section
namespace Erdos3.VectorPolynomial
variable {σ ι R S V : Type*} [CommRing R] [CommRing S]
  [AddCommGroup V] [Module R V]
variable [Fintype ι] [Module S V]
end Erdos3.VectorPolynomial
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open MvPolynomial
open scoped Pointwise
variable {σ R : Type*} [CommRing R]
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
open scoped BigOperators Pointwise
variable {σ : Type*}
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
variable {σ R S : Type*} [CommRing R] [CommRing S]
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
open scoped BigOperators
variable {σ τ R : Type*} [CommRing R]
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
variable {σ : Type*} [Fintype σ]
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
variable {σ : Type*}
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
open scoped BigOperators
variable {σ τ R : Type*} [CommRing R]
namespace SlotAffine
variable [Fintype τ] {h : ℕ}
end SlotAffine
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
variable {U B R : Type*} [CommRing R]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {σ τ : Type*} [Fintype τ]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CircleFourier
end Erdos3.CircleFourier
namespace Erdos3.CyclicBohr
variable {N : ℕ} [NeZero N]
end Erdos3.CyclicBohr
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped NNReal
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators NNReal
variable {ι : Type*} [Fintype ι]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicBohr.Set
open Finset
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ndilate (B : Set N) (t : ℝ≥0) : Set N := B.dilate t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_ndilate (B : Set N) (t : ℝ≥0) :
    (B.ndilate t).radius = t * B.radius := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, ndilate]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_ndilate (B : Set N) (t : ℝ≥0) :
    (B.ndilate t).rank = B.rank := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ndilate_one (B : Set N) : B.ndilate 1 = B := by simp [ndilate, dilate_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ndilate_ndilate (B : Set N) (s t : ℝ≥0) :
    (B.ndilate s).ndilate t = B.ndilate (t * s) := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_dilate, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, ndilate]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carrier_ndilate_mono {B : Set N} {s t : ℝ≥0} (hst : s ≤ t) :
    (B.ndilate s).carrier ⊆ (B.ndilate t).carrier :=
  B.dilate_mono s.coe_nonneg (by exact_mod_cast hst)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsRankRegular (B : Set N) : Prop :=
  let d : ℕ := 2 * max B.rank 1
  ∀ kappa : ℝ≥0,
    kappa ≤ 1 / (100 * (d : ℝ≥0)) →
      (1 - 100 * (d : ℝ) * (kappa : ℝ)) * (B.carrier.card : ℝ) ≤
          ((B.ndilate (1 - kappa)).carrier.card : ℝ) ∧
      ((B.ndilate (1 + kappa)).carrier.card : ℝ) ≤
          (1 + 100 * (d : ℝ) * (kappa : ℝ)) * (B.carrier.card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isRankRegular_ndilate_iff (B : Set N) (rho : ℝ≥0) :
    (B.ndilate rho).IsRankRegular ↔
      let d : ℕ := 2 * max B.rank 1
      ∀ kappa : ℝ≥0,
        kappa ≤ 1 / (100 * (d : ℝ≥0)) →
          (1 - 100 * (d : ℝ) * (kappa : ℝ)) *
                ((B.ndilate rho).carrier.card : ℝ) ≤
              ((B.ndilate ((1 - kappa) * rho)).carrier.card : ℝ) ∧
          ((B.ndilate ((1 + kappa) * rho)).carrier.card : ℝ) ≤
              (1 + 100 * (d : ℝ) * (kappa : ℝ)) *
                ((B.ndilate rho).carrier.card : ℝ) := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, IsRankRegular, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_card_growth_lt_five_mul_rank (B : Set N) (hB : 0 < B.radius) :
    Real.log ((B.ndilate (5 / 4)).carrier.card : ℝ) -
        Real.log ((B.ndilate (1 / 4)).carrier.card : ℝ) <
      5 * (2 * max B.rank 1 : ℕ) := by
  classical
  let d : ℕ := 2 * max B.rank 1
  have hcard : (B.ndilate (5 / 4)).carrier.card ≤
      9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card := by
    calc
      (B.ndilate (5 / 4)).carrier.card ≤ (B.ndilate 2).carrier.card :=
        Finset.card_le_card (carrier_ndilate_mono
          (show (5 / 4 : NNReal) ≤ 2 by
            rw [div_le_iff₀ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : NNReal) < 4)]
            norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]))
      _ ≤ 9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card :=
        by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, ndilate] using card_two_le_nine_pow_three_rank_mul_card_quarter B hB
  have hsmall_pos : (0 : ℝ) < (B.ndilate (1 / 4)).carrier.card := by
    exact_mod_cast (B.ndilate (1 / 4)).carrier_nonempty.card_pos
  have hlarge_pos : (0 : ℝ) < (B.ndilate (5 / 4)).carrier.card := by
    exact_mod_cast (B.ndilate (5 / 4)).carrier_nonempty.card_pos
  have hlog := Real.log_le_log hlarge_pos (show
      ((B.ndilate (5 / 4)).carrier.card : ℝ) ≤
        ((9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card : ℕ) : ℝ) by
      exact_mod_cast hcard)
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hsmall_pos.ne',
    Real.log_pow] at hlog
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (show 0 < d by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, d])
  have hlog9 : Real.log (9 : ℝ) < 10 / 3 := by
    have h := Real.log_le_log (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : ℝ) < 9)
      (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (9 : ℝ) ≤ 2 ^ 4)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  have hmain : (3 * B.rank : ℕ) * Real.log (9 : ℝ) < 5 * d := by
    have hpos : (0 : ℝ) < (max B.rank 1 : ℕ) := by positivity
    have hrank : (B.rank : ℝ) ≤ (max B.rank 1 : ℕ) := by exact_mod_cast le_max_left B.rank 1
    push_cast
    calc
      3 * (B.rank : ℝ) * Real.log 9 ≤ 3 * (max B.rank 1 : ℕ) * Real.log 9 := by gcongr
      _ < 3 * (max B.rank 1 : ℕ) * (10 / 3) := by gcongr
      _ = 5 * d := by dsimp [d]; push_cast; ring
  dsimp [d] at hmain ⊢
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def normalizedLogCard (B : Set N) (s : ℝ) : ℝ :=
  Real.log ((B.ndilate s.toNNReal).carrier.card : ℝ) /
    (2 * max B.rank 1 : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalizedLogCard_monotone (B : Set N) :
    Monotone B.normalizedLogCard := by
  intro s t hst
  dsimp [normalizedLogCard]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log
  · exact_mod_cast (B.ndilate s.toNNReal).carrier_nonempty.card_pos
  · exact_mod_cast Finset.card_le_card
      (carrier_ndilate_mono (B := B) (Real.toNNReal_mono hst))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalizedLogCard_buffer_growth (B : Set N) (hB : 0 < B.radius) :
    B.normalizedLogCard (5 / 4) - B.normalizedLogCard (1 / 4) < 5 := by
  classical
  have h := log_card_growth_lt_five_mul_rank B hB
  have hd : (0 : ℝ) < (2 * max B.rank 1 : ℕ) := by positivity
  have h54 : Real.toNNReal (5 / 4 : ℝ) = (5 / 4 : NNReal) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])]
    norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  have h14 : Real.toNNReal (1 / 4 : ℝ) = (1 / 4 : NNReal) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])]
    norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  dsimp [normalizedLogCard]
  rw [h54, h14]
  rw [div_sub_div_same]
  exact (div_lt_iff₀ hd).2 (by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, mul_comm] using h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rankRegular_ndilate (B : Set N) (hB : 0 < B.radius) :
    ∃ rho : NNReal, 1 / 2 ≤ rho ∧ rho ≤ 1 ∧
      (B.ndilate rho).IsRankRegular := by
  classical
  let d : ℕ := 2 * max B.rank 1
  obtain ⟨r, hr, hlip⟩ := exists_regular_point_of_monotone
    B.normalizedLogCard (normalizedLogCard_monotone B)
      (normalizedLogCard_buffer_growth B hB)
  let rho : NNReal := r.toNNReal
  have hrho : (rho : ℝ) = r := Real.coe_toNNReal r (by linarith [hr.1])
  have hrho_half : (1 / 2 : NNReal) ≤ rho := by
    rw [← NNReal.coe_le_coe, hrho]
    norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
    exact hr.1
  have hrho_one : rho ≤ 1 := by
    rw [← NNReal.coe_le_coe, hrho]
    norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
    exact hr.2
  refine ⟨rho, hrho_half, hrho_one, ?_⟩
  rw [isRankRegular_ndilate_iff]
  dsimp only [rank_ndilate]
  intro kappa hkappa
  have hdposN : 0 < d := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, d]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hdposN
  have hkappa_one : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one]
    · exact_mod_cast (show 1 ≤ 100 * d by omega)
    · positivity
  have hkappa_real : (kappa : ℝ) ≤ 1 / (100 * (d : ℝ)) := by
    exact_mod_cast hkappa
  let sminus : NNReal := (1 - kappa) * rho
  let splus : NNReal := (1 + kappa) * rho
  have hkreal : (kappa : ℝ) ≤ 1 / 100 := by
    calc
      (kappa : ℝ) ≤ 1 / (100 * (d : ℝ)) := hkappa_real
      _ ≤ 1 / 100 := by
        apply div_le_div_of_nonneg_left (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
        have hd_one : (1 : ℝ) ≤ d := by
          exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
        nlinarith
  have hrho_real : (1 / 2 : ℝ) ≤ rho ∧ (rho : ℝ) ≤ 1 := by
    exact ⟨by exact_mod_cast hrho_half, by exact_mod_cast hrho_one⟩
  have hsminus_buf : (sminus : ℝ) ∈ Erdos100Aux.rootIcc (1 / 4 : ℝ) (5 / 4) := by
    dsimp [sminus]
    rw [NNReal.coe_sub hkappa_one]
    simp only [NNReal.coe_one]
    have hk_lower : (99 / 100 : ℝ) ≤ 1 - (kappa : ℝ) := by
      nlinarith
    constructor
    · calc
        (1 / 4 : ℝ) ≤ (99 / 100) * (1 / 2) := by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
        _ ≤ (1 - (kappa : ℝ)) * (rho : ℝ) := by
          exact mul_le_mul hk_lower hrho_real.1 (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
            (sub_nonneg.mpr (by exact_mod_cast hkappa_one))
    · calc
        (1 - (kappa : ℝ)) * (rho : ℝ) ≤ 1 * rho :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity)) (by positivity)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hrho_real.2 (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
        _ ≤ 5 / 4 := by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  have hsplus_buf : (splus : ℝ) ∈ Erdos100Aux.rootIcc (1 / 4 : ℝ) (5 / 4) := by
    dsimp [splus]
    constructor <;> nlinarith
  have hdistminus : |(sminus : ℝ) - r| ≤ (kappa : ℝ) := by
    rw [← hrho]
    dsimp [sminus]
    rw [NNReal.coe_sub hkappa_one]
    simp only [NNReal.coe_one]
    have hrnonneg : (0 : ℝ) ≤ rho := by positivity
    rw [show (1 - (kappa : ℝ)) * (rho : ℝ) - rho = -(kappa * rho) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hrnonneg)]
    nlinarith [hrho_real.2]
  have hdistplus : |(splus : ℝ) - r| ≤ (kappa : ℝ) := by
    rw [← hrho]
    dsimp [splus]
    have hrnonneg : (0 : ℝ) ≤ rho := by positivity
    rw [show (1 + (kappa : ℝ)) * (rho : ℝ) - rho = kappa * rho by ring,
      abs_of_nonneg (mul_nonneg (by positivity) hrnonneg)]
    nlinarith [hrho_real.2]
  have hlipminus := hlip (sminus : ℝ) hsminus_buf
  have hlipplus := hlip (splus : ℝ) hsplus_buf
  simp only [normalizedLogCard, Real.toNNReal_coe,
    show r.toNNReal = rho by rfl] at hlipminus hlipplus
  change
    |Real.log ((B.ndilate sminus).carrier.card : ℝ) / d -
      Real.log ((B.ndilate rho).carrier.card : ℝ) / d| ≤
        60 * |(sminus : ℝ) - r| at hlipminus
  change
    |Real.log ((B.ndilate splus).carrier.card : ℝ) / d -
      Real.log ((B.ndilate rho).carrier.card : ℝ) / d| ≤
        60 * |(splus : ℝ) - r| at hlipplus
  rw [div_sub_div_same, abs_div, abs_of_pos hdpos] at hlipminus hlipplus
  have hlogminus :
      Real.log ((B.ndilate rho).carrier.card : ℝ) -
          Real.log ((B.ndilate sminus).carrier.card : ℝ) ≤
        60 * d * (kappa : ℝ) := by
    have habs := (div_le_iff₀ hdpos).mp hlipminus
    calc
      _ ≤ |Real.log ((B.ndilate sminus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      _ ≤ 60 * |(sminus : ℝ) - r| * d := habs
      _ ≤ 60 * (kappa : ℝ) * d := by gcongr
      _ = 60 * d * (kappa : ℝ) := by ring
  have hlogplus :
      Real.log ((B.ndilate splus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ) ≤
        60 * d * (kappa : ℝ) := by
    have habs := (div_le_iff₀ hdpos).mp hlipplus
    calc
      _ ≤ |Real.log ((B.ndilate splus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ)| := le_abs_self _
      _ ≤ 60 * |(splus : ℝ) - r| * d := habs
      _ ≤ 60 * (kappa : ℝ) * d := by gcongr
      _ = 60 * d * (kappa : ℝ) := by ring
  let u : ℝ := 100 * d * (kappa : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    calc
      100 * (d : ℝ) * (kappa : ℝ) ≤
          100 * d * (1 / (100 * d)) := by gcongr
      _ = 1 := by field_simp
  have hslope : 60 * d * (kappa : ℝ) = (3 / 5 : ℝ) * u := by
    dsimp [u]
    ring
  constructor
  · change (1 - u) * ((B.ndilate rho).carrier.card : ℝ) ≤
      ((B.ndilate sminus).carrier.card : ℝ)
    by_cases hu : u = 1
    · rw [hu]
      norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
    · have hu_lt : u < 1 := lt_of_le_of_ne hu1 hu
      have honeu : 0 < 1 - u := sub_pos.mpr hu_lt
      have hcenter : (0 : ℝ) < (B.ndilate rho).carrier.card := by
        exact_mod_cast (B.ndilate rho).carrier_nonempty.card_pos
      have hinner : (0 : ℝ) < (B.ndilate sminus).carrier.card := by
        exact_mod_cast (B.ndilate sminus).carrier_nonempty.card_pos
      rw [← Real.log_le_log_iff (mul_pos honeu hcenter) hinner]
      rw [Real.log_mul (sub_ne_zero.mpr (Ne.symm hu)) hcenter.ne']
      have hlogone := Real.log_le_sub_one_of_pos honeu
      rw [hslope] at hlogminus
      nlinarith
  · change ((B.ndilate splus).carrier.card : ℝ) ≤
      (1 + u) * ((B.ndilate rho).carrier.card : ℝ)
    have hcenter : (0 : ℝ) < (B.ndilate rho).carrier.card := by
      exact_mod_cast (B.ndilate rho).carrier_nonempty.card_pos
    have houter : (0 : ℝ) < (B.ndilate splus).carrier.card := by
      exact_mod_cast (B.ndilate splus).carrier_nonempty.card_pos
    rw [← Real.log_le_log_iff houter (mul_pos (by linarith) hcenter)]
    rw [Real.log_mul (by linarith) hcenter.ne']
    have hlogone := Real.le_log_one_add_of_nonneg hu0
    have hfrac : (3 / 5 : ℝ) * u ≤ 2 * u / (u + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    rw [hslope] at hlogplus
    linarith
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3
open scoped BigOperators NNReal
variable {ι : Type*} [Fintype ι]
end Erdos3
end
section
namespace Erdos3.CyclicBohr.Set
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3.CyclicBohr.Set
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_mem_ndilate {B : Set N} {r s : ℝ≥0} {x y : ZMod N}
    (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ B.ndilate r) (hy : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); y ∈ B.ndilate s) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    x + y ∈ B.ndilate (r + s) := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  simpa only [ndilate, NNReal.coe_add] using add_mem_dilate r.coe_nonneg s.coe_nonneg hx hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub_mem_ndilate {B : Set N} {r s : ℝ≥0} {x y : ZMod N}
    (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ B.ndilate r) (hy : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); y ∈ B.ndilate s) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    x - y ∈ B.ndilate (r + s) := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  simpa only [ndilate, NNReal.coe_add] using sub_mem_dilate r.coe_nonneg s.coe_nonneg hx hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniformMass_translation_le_shell (B : Set N) {kappa : ℝ≥0}
    (hkappa : kappa ≤ 1) {t : ZMod N} (ht : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); t ∈ B.ndilate kappa) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    ∑ x : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); ZMod N, |realUniformMass B.carrier (x - t) - realUniformMass B.carrier x| ≤
      (((B.ndilate (1 + kappa)).carrier.card : ℝ) - (B.ndilate (1 - kappa)).carrier.card) /
        B.carrier.card := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  apply Erdos3.uniformMass_translation_le_shell
  · intro x hx
    constructor
    · have h := carrier_ndilate_mono (B := B) (show 1 - kappa ≤ 1 from tsub_le_self) hx
      simpa only [ndilate_one] using h
    · have h := sub_mem_ndilate (B := B) hx ht
      simpa only [tsub_add_cancel_of_le hkappa, ndilate_one, mem_iff, mem_carrier] using h
  · intro x hx
    rcases hx with hx | hx
    · have h := carrier_ndilate_mono (B := B) (show (1 : ℝ≥0) ≤ 1 + kappa from le_self_add)
      apply h
      simpa only [ndilate_one] using hx
    · have h := add_mem_ndilate (B := B) (r := 1) (s := kappa)
        (x := x - t) (y := t) (by simpa only [ndilate_one, mem_iff, mem_carrier] using hx) ht
      simpa only [sub_add_cancel, mem_iff, mem_carrier] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniformMass_translation_le_of_rankRegular {B : Set N} (hreg : B.IsRankRegular)
    {kappa : ℝ≥0} (hkappa : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); kappa ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    {t : ZMod N} (ht : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); t ∈ B.ndilate kappa) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    ∑ x : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); ZMod N, |realUniformMass B.carrier (x - t) - realUniformMass B.carrier x| ≤
      400 * ((max B.rank 1 : ℕ) : ℝ) * (kappa : ℝ) := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  have hkappa_one : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one]
    · exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
    · positivity
  have hcards := hreg kappa hkappa
  have hcenter : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.card_pos
  apply (uniformMass_translation_le_shell B hkappa_one ht).trans
  rw [div_le_iff₀ hcenter]
  push_cast at hcards ⊢
  nlinarith [hcards.1, hcards.2]
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3.CyclicBohr.Set
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3.LocalConvolution
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
end Erdos3.LocalConvolution
end
section
namespace Erdos3.CyclicBohr.Set
open scoped NNReal
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def whole : Set N := ofFrequencies {0} 1 (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_whole : (whole : Set N).rank = 1 := by simp [whole, rank, ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_whole : (whole : Set N).radius = 1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carrier_whole : (whole : Set N).carrier = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.character_zero_index, whole, mem_carrier, ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_controlled_regular_subdilate (B : Set N) (hB : 0 < B.radius)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : Set N, C.frequencies = B.frequencies ∧ C.IsRankRegular ∧
      (r : ℝ) * B.radius / 2 ≤ C.radius ∧ C.radius ≤ r * B.radius ∧
      C.carrier ⊆ (B.ndilate r).carrier ∧
      ((r : ℝ) / 4) ^ (4 * B.rank) * (B.carrier.card : ℝ) ≤ C.carrier.card := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  have hB0 : 0 < (B.ndilate r).radius := by
    rw [radius_ndilate]
    exact mul_pos hrR hB
  obtain ⟨rho, hrho0, hrho1, hreg⟩ := exists_rankRegular_ndilate (B.ndilate r) hB0
  let C := (B.ndilate r).ndilate rho
  have hrho0R : (1 / 2 : ℝ) ≤ rho := by exact_mod_cast hrho0
  have hrho1R : (rho : ℝ) ≤ 1 := by exact_mod_cast hrho1
  have hC : C.radius = (rho : ℝ) * ((r : ℝ) * B.radius) := by simp only [C, radius_ndilate]
  refine ⟨C, rfl, hreg, ?_, ?_, ?_, ?_⟩
  · rw [hC]
    nlinarith [mul_nonneg hrR.le hB.le]
  · rw [hC]
    nlinarith [mul_nonneg hrR.le hB.le]
  · have h := carrier_ndilate_mono (B := B.ndilate r) hrho1
    simpa only [ndilate_one] using h
  · have hprod : 0 < (rho : ℝ) * r := mul_pos (by linarith) hrR
    have hprod1 : (rho : ℝ) * r ≤ 1 := by nlinarith
    have hvol := relative_card_lower_bound B hB hprod hprod1
    have hlower : (r : ℝ) / 4 ≤ ((rho : ℝ) * r) / 2 := by nlinarith
    have hcost := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ r / 4 by positivity) hlower (4 * B.rank))
      (Nat.cast_nonneg B.carrier.card : (0 : ℝ) ≤ B.carrier.card)
    have hfull := hcost.trans hvol
    simpa only [C, ndilate, dilate_dilate] using hfull
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3.CyclicBohr.Set
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3.CyclicBohr.Set
open scoped NNReal
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carrier_ndilate_whole (t : ℝ≥0) :
    ((whole : Set N).ndilate t).carrier = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.character_zero_index, mem_carrier, whole, ndilate, ofFrequencies, dilate]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isRankRegular_whole : (whole : Set N).IsRankRegular := by
  intro kappa _
  simp only [rank_whole, max_self, Nat.mul_one, Nat.cast_ofNat, carrier_whole,
    carrier_ndilate_whole]
  have hcard : (0 : ℝ) ≤ (Finset.univ : Finset (ZMod N)).card := Nat.cast_nonneg _
  constructor <;> nlinarith [mul_nonneg kappa.coe_nonneg hcard]
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3.CyclicBohr.Set
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
end Erdos3.CyclicBohr.Set
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicBohr.Set
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
end Erdos3.CyclicBohr.Set
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3.WeightedSifting
open scoped BigOperators
variable {Ω ι κ : Type*}
variable [Fintype Ω]
end Erdos3.WeightedSifting
end
section
namespace Erdos3.WeightedSifting
open scoped BigOperators
variable {Ω ι κ : Type*} [Fintype Ω] [Nonempty Ω]
end Erdos3.WeightedSifting
end
section
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos3.LocalConvolution
end
end OAI
end

