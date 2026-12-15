import Conjectures.Goldbach.PcSphericalMobiusParity.SphFactor

open Finset SpherePC PCDist
noncomputable section
namespace CheckDD

variable {α β : Type} [DecidableEq β]

theorem mass_l2 {s : Finset α} {k : α → β} {f : α → ℂ} {M : ℝ} (hn : s.Nonempty)
    (h : (((s.card:ℝ)⁻¹ * ∑ v ∈ s.image k,
      let t := s.filter fun y => k y = v
      (t.card:ℝ) * ‖(t.card:ℂ)⁻¹ * ∑ y ∈ t, f y‖^2) ^ (1/2:ℝ)) ≤ M) :
    mass s k f ≤ (s.card:ℝ) * M := by
  let V := fun x => ((fiber s k x).card:ℝ)⁻¹ * ‖∑ y ∈ fiber s k x, f y‖
  have he : ∑ x ∈ s, V x ^ 2 = ∑ v ∈ s.image k,
      let t := s.filter fun y => k y = v
      (t.card:ℝ) * ‖(t.card:ℂ)⁻¹ * ∑ y ∈ t, f y‖^2 := by
    rw [← partition_sum s k]
    refine sum_congr rfl fun v hv => ?_
    dsimp only
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => by
      simp only [V,fiber,(mem_filter.mp hy).2,norm_mul,norm_inv,Complex.norm_natCast]
  rw [← he,← Real.sqrt_eq_rpow] at h
  rw [mass_le_iff,← inv_mul_le_iff₀ (Nat.cast_pos.mpr hn.card_pos)]
  exact (Real.le_sqrt_of_sq_le (avgsq hn V)).trans h

variable {h b d : ℕ} {F : ℕ → ℝ} {U : Finset (Fin h)} {S : Box h}

def gain (b h : ℕ) := ((b^h:ℕ):ℝ)^(-(1/3000:ℝ))
def read (b : ℕ) (F : ℕ → ℝ) (x : Fin h → ℕ) := F (value b x)
def frozen (U : Finset (Fin h)) (x : Fin h → ℕ) := fun i => if i ∈ U then 0 else x i
def subBox (S : Box h) (U : Finset (Fin h)) (x : Fin h → ℕ) : Box h :=
  fun i => if i ∈ U then S i else {x i}

theorem parity_small (hb : 100 ≤ b) (hu : Uᶜ.card ≤ h/10000)
    (hlt : ∀ i, ∀ a ∈ S i, a < b) (hf : Flat (b^h) F)
    (hl : ∀ i ∈ U, ∃ s m, Dp.Valid b d m ∧ S i = Ico s (s+m))
    (θ : Fin h → ℝ) {x} (hx : x ∈ grid S) :
    let T := grid (subBox S U x)
    mass T (Dp.proj d) (phased (read b F) θ) ≤ (T.card:ℝ)*gain b h := by
  intro T
  have hp : x ∈ T := mem.mpr fun i => by
    unfold subBox;split
    · exact mem.mp hx i
    · simp
  have hn (i) : (subBox S U x i).Nonempty := ⟨x i,mem.mp hp i⟩
  have ha (i) (a) (hh : a ∈ subBox S U x i) : a < b := by
    unfold subBox at hh
    split at hh
    · exact hlt i a hh
    · rw [mem_singleton.mp hh]; exact hlt i _ (mem.mp hx i)
  have h1 := Dp.steps (d := d) Conjectures.Goldbach.PcSingleStepFourierMoments hb
    (subBox S U x) Uᶜ (fun i hi => ⟨x i,ite_eq_right (mem_compl.mp hi)⟩)
    (fun i hi => by
      have hh : i ∈ U := by simpa using hi
      obtain ⟨s,m,hv,he⟩ := hl i hh
      exact ⟨s,m,hv,by simp [subBox,hh,he]⟩)
  have h2 := (flat_complex (pow_pos (by omega : 0 < b) h) hf).1
  have h3 := Dp.conclude hb (subBox S U x) Uᶜ hu ha hn h1 θ (fun u => (F u:ℂ))
    zero_lt_one hf.2 h2
  rw [Real.one_rpow,one_mul] at h3
  exact mass_l2 ⟨x,hp⟩ h3

theorem cut_fiber (U : Finset (Fin h)) {x} (hx : x ∈ grid S) :
    fiber (grid S) (frozen U) x = grid (subBox S U x) := by
  ext y
  rw [fiber,mem_filter,mem,mem,funext_iff]
  constructor
  · rintro ⟨hy,he⟩ i
    unfold subBox; split
    · exact hy i
    · next hi => simpa [frozen,hi] using he i
  · intro hy
    constructor
    · intro i
      specialize hy i
      unfold subBox at hy
      split at hy
      · exact hy
      · rw [mem_singleton.mp hy];exact mem.mp hx i
    · intro i
      specialize hy i
      by_cases hi : i ∈ U
      · simp [frozen,hi]
      · simpa [frozen,hi,subBox] using hy

end CheckDD
