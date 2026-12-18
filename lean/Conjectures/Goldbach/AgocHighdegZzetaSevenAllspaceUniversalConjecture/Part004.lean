import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part003
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exponential

-- Boson
section
open scoped InnerProductSpace ComplexConjugate
namespace Seven
noncomputable section

variable {β : Type*} {n : ℕ}

abbrev Sector (β : Type*) (n : ℕ) := MaskSpace (Fin n) β

def particles (w : Fin n → β) : Multiset β := ∑ i, {w i}

lemma particles_erase (w : Fin (n+1) → β) (i : Fin (n+1)) :
    particles w = {w i} + particles (i.removeNth w) :=
  Fin.sum_univ_succAbove (fun j => ({w j} : Multiset β)) i

lemma particles_insert (i : Fin (n+1)) (v : β) (w : Fin n → β) :
    particles (i.insertNth v w) = {v} + particles w := by
  rw [particles_erase _ i, Fin.insertNth_apply_same, Fin.removeNth_insertNth]

lemma particles_cons (v : β) (w : Fin n → β) :
    particles (Fin.cons v w) = {v} + particles w := by
  rw [particles_erase _ 0, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons]

lemma particles_sum (f : β → ℂ) (w : Fin n → β) :
    ((particles w).map f).sum = ∑ i, f (w i) := by
  induction n with
  | zero => simp [particles]
  | succ n ih =>
    rw [particles_erase w 0, Multiset.map_add, Multiset.sum_add, ih,
      Fin.sum_univ_succ]
    simp [Fin.removeNth]

/-- The value of the wave function depends only on the multiset. -/
def Boson (f : Sector β n) := ∃ g : Multiset β → ℂ, ∀ w, f w = g (particles w)

lemma Boson.insert {f : Sector β (n+1)} (hf : Boson f)
    (i : Fin (n+1)) (v : β) (w : Fin n → β) :
    f (i.insertNth v w) = f (Fin.cons v w) := by
  obtain ⟨g,hg⟩ := hf
  rw [hg, hg, particles_insert, particles_cons]

variable [Fintype β]

def removeOne (a : β → ℂ) (f : Sector β (n+1)) : Sector β n :=
  WithLp.toLp 2 fun w => ∑ v, conj (a v) * f (Fin.cons v w)

def insertOne (a : β → ℂ) (f : Sector β n) : Sector β (n+1) :=
  WithLp.toLp 2 fun w => ∑ i, a (w i) * f (i.removeNth w)

lemma remove_one_apply (a : β → ℂ) (f : Sector β (n+1)) (w : Fin n → β) :
    removeOne a f w = ∑ v, conj (a v) * f (Fin.cons v w) := rfl

omit [Fintype β] in
lemma insert_one_apply (a : β → ℂ) (f : Sector β n) (w : Fin (n+1) → β) :
    insertOne a f w = ∑ i, a (w i) * f (i.removeNth w) := rfl

lemma Boson.remove_one {f : Sector β (n+1)} (hf : Boson f) (a : β → ℂ) :
    Boson (removeOne a f) := by
  obtain ⟨g,hg⟩ := hf
  exact ⟨fun m => ∑ v, conj (a v) * g ({v}+m), fun w => by
    simp only [remove_one_apply, hg, particles_cons]⟩

omit [Fintype β] in
lemma Boson.insert_one {f : Sector β n} (hf : Boson f) (a : β → ℂ) :
    Boson (insertOne a f) := by
  classical
  obtain ⟨g,hg⟩ := hf
  refine ⟨fun m => (m.map fun v => a v * g (m.erase v)).sum, fun w => ?_⟩
  dsimp only
  rw [particles_sum, insert_one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg, particles_erase w i, Multiset.singleton_add, Multiset.erase_cons_head]

def sectorLift (a : β → ℂ) (i : Fin (n+1)) (f : Sector β n) : Sector β (n+1) :=
  WithLp.toLp 2 fun w => a (w i) * f (i.removeNth w)

omit [Fintype β] in
lemma sectorLift_apply (a : β → ℂ) (i : Fin (n+1)) (f : Sector β n)
    (w : Fin (n+1) → β) :
    sectorLift a i f w = a (w i) * f (i.removeNth w) := rfl

lemma sectorLift_norm {a : β → ℂ} (ha : ∑ v, ‖a v‖^2 = 1) (i : Fin (n+1))
    (f : Sector β n) : ‖sectorLift a i f‖^2 = ‖f‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq f]
  calc
    _ = ∑ z : β × (Fin n → β), ‖a z.1‖^2 * ‖f z.2‖^2 := by
      symm
      refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => β) i) _ _ ?_
      intro z
      rw [Fin.insertNthEquiv_apply, sectorLift_apply, Fin.insertNth_apply_same,
        Fin.removeNth_insertNth, norm_mul, mul_pow]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, ha, one_mul]

lemma sectorLift_remove {f : Sector β (n+1)} (hf : Boson f)
    (a : β → ℂ) (i : Fin (n+1)) :
    maskKernel i a a f = sectorLift a i (removeOne a f) := by
  apply PiLp.ext
  intro w
  rw [mask_kernel_apply, sectorLift_apply, remove_one_apply]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have hu : Function.update w i v = i.insertNth v (i.removeNth w) := by
    rw [Fin.eq_insertNth_iff]
    simp
  rw [hu, hf.insert]

lemma sectorLift_commute (a : β → ℂ) (i : Fin (n+1)) (j : Fin n) (f : Sector β n) :
    maskKernel (i.succAbove j) a a (sectorLift a i f) =
      sectorLift a i (maskKernel j a a f) := by
  apply PiLp.ext
  intro w
  have he (v : β) :
      i.removeNth (Function.update w (i.succAbove j) v) =
      Function.update (i.removeNth w) j v := by
    funext t
    by_cases ht : t = j
    · simp [ht, Fin.removeNth_apply]
    simp [Fin.removeNth_apply, Function.update_of_ne ht,
      Function.update_of_ne (i.succAbove_right_injective.ne ht)]
  simp only [mask_kernel_apply, sectorLift_apply, he, Fin.removeNth_apply,
    Function.update_of_ne (Fin.succAbove_ne i j).symm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def sectorEnergy (a : β → ℂ) (j : ℕ) (f : Sector β n) :=
  jointEnergy (fun i => maskKernel i a a) Finset.univ 0 j f

lemma sectorLift_energy {a : β → ℂ} (ha : ∑ v, ‖a v‖^2 = 1) (i : Fin (n+1))
    (j : ℕ) (f : Sector β n) :
    jointEnergy (fun d => maskKernel d a a) (Finset.univ.map i.succAboveEmb) 0 j
      (sectorLift a i f) = sectorEnergy a j f := by
  unfold sectorEnergy
  induction j generalizing f with
  | zero => exact sectorLift_norm ha i _
  | succ j ih =>
    simp only [jointEnergy, Nat.cast_zero, zero_mul, zero_add, Finset.sum_map,
      Fin.coe_succAboveEmb, sectorLift_commute, ih]

lemma sector_remove_bound {a : β → ℂ} (ha : ∑ v, ‖a v‖^2 = 1)
    {f : Sector β (n+1)} (hf : Boson f) (j : ℕ) :
    (n+1:ℝ) * sectorEnergy a j (removeOne a f) ≤ sectorEnergy a (j+1) f := by
  have hr (i : Fin (n+1)) : sectorEnergy a j (removeOne a f) ≤
      sectorEnergy a j (maskKernel i a a f) := by
    rw [← sectorLift_energy ha i, sectorLift_remove hf a i]
    exact joint_mono _ (Finset.subset_univ _) 0 j _
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hr i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_succ] at hsum
  simpa only [sectorEnergy, jointEnergy, Nat.cast_zero, zero_mul, zero_add] using hsum

theorem sector_bound {a : β → ℂ} (ha : ∑ v, ‖a v‖^2 = 1)
    {l : List (Fin n)} (hl : l.Nodup) (hU : l.toFinset = Finset.univ)
    (k : ℕ) {j : ℕ} (hj : 0 < j) (f : Sector β n) :
    sectorEnergy a j f ≤ (k:ℝ)^j * ‖maskAny (fun i => maskKernel i a a) l f‖^2 +
      (n:ℝ)^j * ‖maskHigh (fun i => maskKernel i a a) l k f‖^2 := by
  have hlen : l.length = n := by
    rw [← List.toFinset_card_of_nodup hl, hU, Finset.card_univ, Fintype.card_fin]
  have he : ∑ v, conj (a v) * a v = 1 := by
    simp_rw [mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, ha,
      Complex.ofReal_one]
  have hc (i j : Fin n) (x : Sector β n) :
      maskKernel i a a (maskKernel j a a x) = maskKernel j a a (maskKernel i a a x) := by
    by_cases hi : i = j
    · rw [hi]
    exact mask_kernel_commute hi _ _ _ _ _
  simpa only [sectorEnergy, hU, hlen] using joint_bound (P := fun i => maskKernel i a a)
    (fun i => mask_kernel_plane i he) hc hl k hj f

lemma sector_adjoint (a : β → ℂ) (f : Sector β n) {g : Sector β (n+1)} (hg : Boson g) :
    ⟪insertOne a f, g⟫_ℝ = (n+1:ℝ) * ⟪f, removeOne a g⟫_ℝ := by
  have he : insertOne a f = ∑ i : Fin (n+1), sectorLift a i f := by
    apply PiLp.ext
    intro w
    simp [insert_one_apply, sectorLift_apply]
  have hi (i : Fin (n+1)) : ⟪sectorLift a i f, g⟫_ℝ = ⟪f, removeOne a g⟫_ℝ := by
    simp only [PiLp.inner_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
      RCLike.re_to_complex, ← Complex.re_sum]
    congr 1
    simp only [remove_one_apply, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun w v => conj (a v) * g (Fin.cons v w) * conj (f w)),
      ← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => β) i) _ _ ?_
    intro z
    rw [Fin.insertNthEquiv_apply, sectorLift_apply, Fin.insertNth_apply_same,
      Fin.removeNth_insertNth, hg.insert, map_mul]
    ring
  rw [he, sum_inner]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]

def bosonMass (a : β → ℂ) : ℝ := ∑ v, ‖a v‖^2

lemma bosonMass_eq (a : β → ℂ) : (bosonMass a : ℂ) = ∑ v, conj (a v) * a v := by
  simp only [bosonMass, mul_comm (conj _) _, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

theorem sector_comm_zero (a : β → ℂ) (f : Sector β 0) :
    removeOne a (insertOne a f) = bosonMass a • f := by
  apply PiLp.ext
  intro w
  rw [remove_one_apply, PiLp.smul_apply, Complex.real_smul, bosonMass_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [insert_one_apply, Fin.sum_univ_succ]
  simp [mul_assoc]

theorem sector_comm (a : β → ℂ) (f : Sector β (n+1)) :
    removeOne a (insertOne a f) = bosonMass a • f + insertOne a (removeOne a f) := by
  apply PiLp.ext
  intro w
  have hs (v : β) (i : Fin (n+1)) :
      i.succ.removeNth (Fin.cons v w : Fin (n+2) → β) =
        (Fin.cons v (i.removeNth w) : Fin (n+1) → β) :=
    Fin.cons_comp_succ_succAbove v w i
  rw [remove_one_apply]
  simp only [insert_one_apply, Fin.sum_univ_succ (n := n+1), Fin.cons_zero,
    Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons, hs, PiLp.add_apply,
    PiLp.smul_apply, Complex.real_smul, bosonMass_eq, remove_one_apply,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end Seven
end

-- Fock
section
open scoped InnerProductSpace ComplexConjugate
namespace Seven
noncomputable section

/-- A factorial weight in the inner product keeps all operations rational in real amplitudes. -/
abbrev Fock (β : Type*) := (n : ℕ) → Sector β n

namespace Fock
variable {β : Type*} [Fintype β]

def sym (f : Fock β) := ∀ n, Boson (f n)

def ann (a : β → ℂ) : Fock β →ₗ[ℝ] Fock β where
  toFun f n := removeOne a (f (n+1))
  map_add' f g := by
    funext n
    apply PiLp.ext
    intro w
    simp only [remove_one_apply, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext n
    apply PiLp.ext
    intro w
    simp only [remove_one_apply, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def creAt (a : β → ℂ) (f : Fock β) : Fock β
  | 0 => 0
  | n+1 => insertOne a (f n)

def cre (a : β → ℂ) : Fock β →ₗ[ℝ] Fock β where
  toFun := creAt a
  map_add' f g := by
    funext n
    cases n with
    | zero => simp [creAt]
    | succ n =>
      apply PiLp.ext
      intro w
      simp only [creAt, insert_one_apply, Pi.add_apply, PiLp.add_apply,
        mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext n
    cases n with
    | zero => simp [creAt]
    | succ n =>
      apply PiLp.ext
      intro w
      simp only [creAt, insert_one_apply, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul,
        RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

lemma ann_apply (a : β → ℂ) (f : Fock β) (n : ℕ) : ann a f n = removeOne a (f (n+1)) := rfl
omit [Fintype β] in
lemma cre_zero (a : β → ℂ) (f : Fock β) : cre a f 0 = 0 := rfl
omit [Fintype β] in
lemma cre_succ (a : β → ℂ) (f : Fock β) (n : ℕ) : cre a f (n+1) = insertOne a (f n) := rfl

lemma sym.ann_sym {f : Fock β} (h : sym f) (a : β → ℂ) : sym (ann a f) :=
  fun n => (h (n+1)).remove_one a

omit [Fintype β] in
lemma sym.cre_sym {f : Fock β} (h : sym f) (a : β → ℂ) : sym (cre a f) := by
  intro n
  cases n with
  | zero => exact ⟨fun _ => 0,fun _ => rfl⟩
  | succ n => exact (h n).insert_one a

omit [Fintype β] in
lemma sym.smul {f : Fock β} (h : sym f) (b : ℝ) : sym (b • f) := by
  intro n
  obtain ⟨g,hg⟩ := h n
  refine ⟨fun m => b • g m,fun w => ?_⟩
  rw [Pi.smul_apply, PiLp.smul_apply, hg]

lemma commute (a : β → ℂ) (f : Fock β) :
    ann a (cre a f) = bosonMass a • f + cre a (ann a f) := by
  funext n
  cases n with
  | zero =>
    rw [ann_apply, cre_succ, Pi.add_apply, Pi.smul_apply, cre_zero, add_zero, sector_comm_zero]
  | succ n => exact sector_comm a (f (n+1))

def form (N : ℕ) (f g : Fock β) :=
  ∑ n ∈ Finset.range N, ⟪f n,g n⟫_ℝ / (n.factorial:ℝ)

lemma form_comm (N : ℕ) (f g : Fock β) : form N f g = form N g f :=
  Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm]

lemma form_add (N : ℕ) (f g h : Fock β) : form N f (g+h) = form N f g + form N f h := by
  simp [form, inner_add_right, add_div, Finset.sum_add_distrib]

lemma form_smul (N : ℕ) (f g : Fock β) (b : ℝ) : form N f (b • g) = b * form N f g := by
  simp only [form, Pi.smul_apply, real_inner_smul_right, Finset.mul_sum, mul_div_assoc]

lemma form_nonneg (N : ℕ) (f : Fock β) : 0 ≤ form N f f := by
  simp only [form, real_inner_self_eq_norm_sq]
  exact Finset.sum_nonneg fun _ _ => by positivity

lemma adjoint (a : β → ℂ) (f : Fock β) {g : Fock β} (hg : sym g) (N : ℕ) :
    form (N+1) (cre a f) g = form N f (ann a g) := by
  unfold form
  rw [Finset.sum_range_succ', cre_zero, inner_zero_left, zero_div, add_zero]
  apply Finset.sum_congr rfl
  intro n _
  rw [cre_succ, sector_adjoint _ _ (hg _), ann_apply, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_div_mul_left _ _ (by positivity)]

def power (a : β → ℂ) : ℕ → Fock β → Fock β
  | 0, f => f
  | j+1, f => (j+1:ℝ)⁻¹ • cre a (power a j f)

omit [Fintype β] in
lemma sym.power_sym {f : Fock β} (h : sym f) (a : β → ℂ) (j : ℕ) :
    sym (power a j f) := by
  induction j with
  | zero => exact h
  | succ j ih => exact (ih.cre_sym a).smul _

theorem ann_power (a : β → ℂ) (j : ℕ) (f : Fock β) :
    ann a (power a (j+1) f) =
      bosonMass a • power a j f + power a (j+1) (ann a f) := by
  induction j with
  | zero => simp [power, commute]
  | succ j ih =>
    rw [power, map_smul, commute, ih, map_add, map_smul,
      show power a (j+1+1) (ann a f) =
        ((↑(j+1:ℕ):ℝ)+1)⁻¹ • cre a (power a (j+1) (ann a f)) from rfl,
      show power a (j+1) f = (j+1:ℝ)⁻¹ • cre a (power a j f) from rfl, Nat.cast_succ]
    have hx : ((j:ℝ)+1+1) ≠ 0 := by positivity
    have hy : ((j:ℝ)+1) ≠ 0 := by positivity
    match_scalars
    all_goals field_simp
    ring

lemma form_smul_left (N : ℕ) (f g : Fock β) (b : ℝ) :
    form N (b • f) g = b * form N f g := by
  rw [form_comm, form_smul, form_comm]

lemma form_zero (f g : Fock β) : form 0 f g = 0 := by simp [form]

lemma form_power (a : β → ℂ) {f g : Fock β} (hg : sym g) (N i j : ℕ) :
    form (N+1) (power a (i+1) f) (power a (j+1) g) =
      (i+1:ℝ)⁻¹ * (bosonMass a * form N (power a i f) (power a j g) +
          form N (power a i f) (power a (j+1) (ann a g))) := by
  rw [power, form_smul_left, adjoint _ _ (hg.power_sym a (j+1)), ann_power, form_add,
    form_smul]

lemma form_single (a : β → ℂ) {f g : Fock β} (hg : sym g) (N i : ℕ) :
    form (N+1) (power a (i+1) f) g =
      (i+1:ℝ)⁻¹ * form N (power a i f) (ann a g) := by
  rw [power, form_smul_left, adjoint _ _ hg]

lemma form_cs (f g : Fock β) (N : ℕ) :
    form N f g ^ 2 ≤ form N f f * form N g g := by
  have h (t : ℝ) := form_nonneg N (f + t • g)
  simp only [form_add, form_comm N (f + _), form_smul, form_smul_left, form_comm N g f] at h
  by_cases hg : form N g g = 0
  · have hh : form N f g = 0 := by
      by_contra hn
      specialize h (-(form N f f + 1) / form N f g)
      rw [hg] at h
      have he : -(form N f f + 1) / form N f g * form N f g =
          -(form N f f + 1) := div_mul_cancel₀ _ hn
      linarith only [h, he, form_nonneg N f]
    rw [hh, hg, zero_pow (by decide : 2≠0), mul_zero]
  have hg' := lt_of_le_of_ne (form_nonneg N g) (Ne.symm hg)
  specialize h (-form N f g / form N g g)
  field_simp at h
  nlinarith

lemma mass_pos (a : β → ℂ) : 0 ≤ bosonMass a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def lower (a : β → ℂ) : ℕ → Fock β → Fock β
  | 0, f => f
  | j+1, f => lower a j (ann a f)

structure Bounded (a : β → ℂ) (k : ℕ) (R : ℝ) (f : Fock β) : Prop where
  symmetric : sym f
  control : ∀ j ≤ k, ∀ N, form N (lower a j f) (lower a j f) ≤ R

variable {a : β → ℂ} {i j k : ℕ} {f g : Fock β} {R S T : ℝ}

lemma Bounded.down (h : Bounded a (k+1) R f) : Bounded a k R (ann a f) :=
  ⟨h.symmetric.ann_sym a, fun j hj => h.control (j+1) (by omega)⟩

lemma Bounded.cut (h : Bounded a k R f) (hl : j ≤ k) : Bounded a j R f :=
  ⟨h.symmetric, fun i hi => h.control i (hi.trans hl)⟩

lemma Bounded.base (h : Bounded a k R f) (N : ℕ) : form N f f ≤ R :=
  h.control 0 (Nat.zero_le _) N

lemma Bounded.nonneg (h : Bounded a k R f) : 0 ≤ R :=
  (form_nonneg 0 f).trans (h.base 0)

private lemma inv_succ (n : ℕ) (x : ℝ) : |(n+1:ℝ)⁻¹ * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n+1:ℝ)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

lemma power_single_bound (hf : Bounded a k R f) (hg : Bounded a i S g)
    (ht : 0 ≤ T) (hp : R*S ≤ T^2) (N : ℕ) :
    |form N (power a i f) g| ≤ T := by
  induction i generalizing N g with
  | zero =>
    rw [power]
    apply le_of_sq_le_sq _ ht
    rw [sq_abs]
    exact (form_cs _ _ _).trans
      ((mul_le_mul (hf.base N) (hg.base N) (form_nonneg _ _) hf.nonneg).trans hp)
  | succ i ih =>
    cases N with
    | zero => simpa only [form_zero,abs_zero] using ht
    | succ N =>
      rw [form_single a hg.symmetric]
      exact (inv_succ i _).trans (ih hg.down N)

lemma power_bound (hf : Bounded a j R f) (hg : Bounded a i S g)
    (ht : 0 ≤ T) (hp : R*S ≤ T^2) (N : ℕ) :
    |form N (power a i f) (power a j g)| ≤ (bosonMass a + 1)^i * T := by
  have hb := mass_pos a
  induction i generalizing j N g with
  | zero =>
    rw [power, pow_zero, one_mul, form_comm]
    exact power_single_bound hg hf ht (by rw [mul_comm]; exact hp) _
  | succ i ih =>
    cases N with
    | zero => rw [form_zero, abs_zero]; positivity
    | succ N =>
      cases j with
      | zero =>
        rw [show power a 0 g = g from rfl]
        apply le_trans (power_single_bound hf hg ht hp _)
        exact le_mul_of_one_le_left ht (one_le_pow₀ (by linarith))
      | succ j =>
        rw [form_power a hg.symmetric]
        refine (inv_succ _ _).trans ((abs_add_le _ _).trans ?_)
        rw [abs_mul, abs_of_nonneg hb, pow_succ', add_mul, one_mul, add_mul, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (ih (hf.cut (Nat.le_succ j)) (hg.cut (Nat.le_succ i)) N) hb)
          (ih hf hg.down N)

def diagonal (a : β → ℂ) (i j : ℕ) :=
  if i = j then bosonMass a ^ i / (i.factorial:ℝ) else 0

lemma diagonal_nonneg (a : β → ℂ) (i j : ℕ) : 0 ≤ diagonal a i j := by
  have := mass_pos a
  unfold diagonal
  split <;> positivity

lemma diagonal_succ (a : β → ℂ) (i j : ℕ) :
    diagonal a (i+1) (j+1) = (i+1:ℝ)⁻¹ * (bosonMass a * diagonal a i j) := by
  simp only [diagonal, Nat.succ.injEq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  split
  · rw [pow_succ', div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  · ring

private lemma first_error (hf : Bounded a k R f) (ha : Bounded a (k-1) S (ann a f))
    (ht : 0 ≤ T) (hp : R*S ≤ T^2) (hi : i+1 ≤ k) (N : ℕ) :
    |form N (power a (i+1) f) f| ≤ T := by
  cases N with
  | zero => simpa only [form_zero, abs_zero] using ht
  | succ N =>
    rw [form_single a hf.symmetric]
    exact (inv_succ i _).trans (power_single_bound hf (ha.cut (by omega)) ht hp N)

set_option maxHeartbeats 650000 in
theorem normal_bound (hf : Bounded a k R f) (ha : Bounded a (k-1) S (ann a f))
    (ht : 0 ≤ T) (hp : R*S ≤ T^2) (hi : i ≤ k) (hj : j ≤ k) (N : ℕ) :
    |form N (power a i f) (power a j f)| ≤
      diagonal a i j * R + (bosonMass a + 1)^i * T := by
  have hb := mass_pos a
  have hR := hf.nonneg
  induction i generalizing j N with
  | zero =>
    cases j with
    | zero =>
      simp only [power, diagonal, ite_true, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, abs_of_nonneg (form_nonneg N f)]
      exact (hf.base N).trans (le_add_of_nonneg_right ht)
    | succ j =>
      rw [show power a 0 f = f from rfl, form_comm, pow_zero, one_mul]
      exact le_add_of_nonneg_of_le (mul_nonneg (diagonal_nonneg _ _ _) hR)
        (first_error hf ha ht hp (by omega) N)
  | succ i ih =>
    cases j with
    | zero =>
      rw [show power a 0 f = f from rfl]
      exact le_add_of_nonneg_of_le (mul_nonneg (diagonal_nonneg _ _ _) hR)
        ((first_error hf ha ht hp (by omega) N).trans
          (le_mul_of_one_le_left ht (one_le_pow₀ (by linarith))))
    | succ j =>
      cases N with
      | zero =>
        rw [form_zero, abs_zero]
        exact add_nonneg (mul_nonneg (diagonal_nonneg _ _ _) hR) (by positivity)
      | succ N =>
        rw [form_power a hf.symmetric, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i+1:ℝ)⁻¹)]
        have hmain := ih (by omega) (show j ≤ k by omega) N
        have herr := power_bound (hf.cut hj) (ha.cut (show i ≤ k-1 by omega)) ht hp N
        refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) ?_
        rw [abs_mul, abs_of_nonneg hb, diagonal_succ]
        refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hmain hb) herr) (by positivity)) ?_
        have hsmall : (i+1:ℝ)⁻¹ * ((bosonMass a + 1)^(i+1) * T) ≤
            (bosonMass a + 1)^(i+1) * T :=
          mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by simp))
        rw [pow_succ] at hsmall ⊢
        linarith only [hsmall]

lemma form_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : Fock β) (g : ι → Fock β) :
    form N f (∑ i ∈ s, g i) = ∑ i ∈ s, form N f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert i s hi ih => rw [Finset.sum_insert hi, form_add, ih, Finset.sum_insert hi]

lemma form_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → Fock β) (g : Fock β) :
    form N (∑ i ∈ s, f i) g = ∑ i ∈ s, form N (f i) g := by
  rw [form_comm, form_sum]
  exact Finset.sum_congr rfl fun _ _ => form_comm _ _ _

def series (a : β → ℂ) (k : ℕ) (f : Fock β) := ∑ i ∈ Finset.range (k+1), power a i f

theorem series_bound (hf : Bounded a k R f) (ha : Bounded a (k-1) S (ann a f))
    (ht : 0 ≤ T) (hp : R*S ≤ T^2) (N : ℕ) :
    form N (series a k f) (series a k f) ≤
      Real.exp (bosonMass a) * R + (k+1:ℝ)^2 * (bosonMass a + 1)^k * T := by
  have hb := mass_pos a
  have hr := hf.nonneg
  unfold series
  rw [form_sum_left]
  let s := Finset.range (k+1)
  let c := (bosonMass a + 1)^k * T
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (diagonal a i j * R + c) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [form_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      refine (le_abs_self _).trans ((normal_bound hf ha ht hp hi' hj' N).trans ?_)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) hi') ht)
    _ = (∑ i ∈ s, bosonMass a ^ i / (i.factorial:ℝ)) * R + (k+1:ℝ)^2 * c := by
      have hd (i) (hi : i ∈ s) : (∑ j ∈ s, diagonal a i j) = bosonMass a ^ i / (i.factorial:ℝ) := by
        simp [diagonal, hi]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl hd]
      simp only [Finset.sum_const, nsmul_eq_mul, s, Finset.card_range, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := by
      rw [mul_assoc (((k:ℝ)+1)^2)]
      exact add_le_add (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hb _) hr) le_rfl

lemma sector_scale (a : β → ℂ) (c : ℝ) (n j : ℕ) (v : Sector β n) :
    sectorEnergy a j (c • v) = c^2 * sectorEnergy a j v := by
  induction j generalizing v with
  | zero =>
    unfold sectorEnergy
    rw [jointEnergy, jointEnergy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  | succ j ih =>
    unfold sectorEnergy at *
    simp only [jointEnergy, Nat.cast_zero, zero_mul, zero_add, map_smul, ih, Finset.mul_sum]

lemma ann_scale (a : β → ℂ) (c : ℝ) (f : Fock β) (n : ℕ) :
    ann (c • a) f n = c • removeOne a (f (n+1)) := by
  apply PiLp.ext
  intro w
  simp only [ann_apply, remove_one_apply, PiLp.smul_apply, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, Finset.mul_sum, mul_assoc]

lemma mass_scale (ha : ∑ v, ‖a v‖^2 = 1) (c : ℝ) :
    bosonMass (c • a) = c^2 := by
  simp only [bosonMass, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum, ha, mul_one]

lemma sector_lower_bound (ha : ∑ v, ‖a v‖^2 = 1) (c : ℝ)
    (hf : sym f) (j n : ℕ) :
    ‖lower (c • a) j f n‖^2 / (n.factorial:ℝ) ≤
    (c^2)^j * sectorEnergy a j (f (n+j)) / ((n+j).factorial:ℝ) := by
  induction j generalizing f with
  | zero => simp [lower, sectorEnergy, jointEnergy]
  | succ j ih =>
    rw [lower]
    apply le_trans (ih (hf.ann_sym (c • a)))
    rw [ann_scale, sector_scale, ← mul_assoc, ← pow_succ, ← Nat.add_assoc, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    have hs := sector_remove_bound ha (hf (n+j+1)) j
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (c^2)^(j+1))) (by positivity))
    exact le_of_eq (by ring)

lemma form_jump (f : Fock β) (N j : ℕ) :
    (∑ n ∈ Finset.range N, ‖f (n+j)‖^2 / ((n+j).factorial:ℝ)) ≤ form (N+j) f f := by
  simp only [form, real_inner_self_eq_norm_sq]
  rw [Nat.add_comm N j, Finset.sum_range_add]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => by positivity)
  exact le_of_eq (Finset.sum_congr rfl (fun n _ =>
    congrArg (fun m : ℕ => ‖f m‖^2 / (m.factorial:ℝ)) (Nat.add_comm n j)))

def Saving (a : β → ℂ) (c : ℝ) (k : ℕ) (ε : ℝ) (f : Fock β) :=
  ∀ n j, 0 < j → j ≤ k → (c^2)^j * sectorEnergy a j (f n) ≤ ε^2 * ‖f n‖^2

variable {c ε : ℝ}

lemma lower_small (ha : ∑ v, ‖a v‖^2 = 1) (hf : sym f) (hR : ∀ N, form N f f ≤ R)
    (hs : Saving a c k ε f) (hj : 0 < j) (hk : j ≤ k) (N : ℕ) :
    form N (lower (c • a) j f) (lower (c • a) j f) ≤ ε^2 * R := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ((form_jump f N j).trans (hR _)) (sq_nonneg ε))
  unfold form
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [real_inner_self_eq_norm_sq, ← mul_div_assoc]
  exact (sector_lower_bound ha c hf j n).trans (div_le_div_of_nonneg_right
    (hs _ j hj hk) (by positivity))

lemma bounds_of_saving (ha : ∑ v, ‖a v‖^2 = 1) (hf : sym f)
    (hR : ∀ N, form N f f ≤ R) (hs : Saving a c k ε f)
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Bounded (c • a) k R f ∧ Bounded (c • a) (k-1) (ε^2 * R) (ann (c • a) f) := by
  have hr := (form_nonneg 0 f).trans (hR _)
  refine ⟨⟨hf,?_⟩,⟨hf.ann_sym _,?_⟩⟩
  · intro j hj N
    cases j with
    | zero => exact hR N
    | succ j =>
      exact (lower_small ha hf hR hs (by omega) hj N).trans
        (mul_le_of_le_one_left hr (pow_le_one₀ he he'))
  intro j hj N
  exact lower_small ha hf hR hs (j := j+1) (by omega) (by omega) N

theorem series_of_saving (ha : ∑ v, ‖a v‖^2 = 1) (hf : sym f)
    (hR : ∀ N, form N f f ≤ R) (hs : Saving a c k ε f)
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (c^2 + 1)^k * ε ≤ 1) (N : ℕ) :
    form N (series (c • a) k f) (series (c • a) k f) ≤
      2 * Real.exp (c^2) * R := by
  obtain ⟨hf',hd⟩ := bounds_of_saving ha hf hR hs hk he he'
  have hr := hf'.nonneg
  have ht : R * (ε^2 * R) ≤ (ε*R)^2 := le_of_eq (by ring)
  apply le_trans (series_bound hf' hd (mul_nonneg he hr) ht N)
  rw [mass_scale ha, ← mul_assoc]
  have hx := Real.add_one_le_exp (c^2)
  have hx' := mul_le_mul_of_nonneg_right (hsmall.trans
    ((le_add_of_nonneg_left (sq_nonneg c)).trans hx)) hr
  linarith only [hx']

end Fock
end
end Seven
end

-- Configurations
section
open scoped InnerProductSpace Classical
namespace Seven
noncomputable section

variable {β α : Type*} {n : ℕ}

lemma particles_card (w : Fin n → β) : (particles w).card = n := by
  induction n with
  | zero => simp [particles]
  | succ n ih =>
    rw [particles_erase w 0, Multiset.card_add, Multiset.card_singleton, ih, Nat.one_add]

variable [Fintype β]

lemma particles_count (s : Finset β) (hs : s.card = n) :
    (∑ w : Fin n → β, if particles w = s.val then (1:ℝ) else 0) = n.factorial := by
  induction n generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp hs]
    simp [particles]
  | succ n ih =>
    have he (v : β) : (∑ w : Fin n → β,
        if particles (Fin.cons v w) = s.val then (1:ℝ) else 0) =
        if v ∈ s then (n.factorial:ℝ) else 0 := by
      by_cases hv : v ∈ s
      · have hcard : (s.erase v).card = n := by rw [Finset.card_erase_of_mem hv, hs]; rfl
        simp only [particles_cons, add_comm ({v} : Multiset β), Multiset.add_singleton_eq_iff,
          Finset.mem_val, hv, true_and, ite_true, ← Finset.erase_val, ih _ hcard]
      · simp only [particles_cons, add_comm ({v} : Multiset β), Multiset.add_singleton_eq_iff,
          Finset.mem_val, hv, false_and, ite_false, Finset.sum_const_zero]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => β)), Fintype.sum_prod_type]
    have hx := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => he v
    rw [show (∑ v, if v ∈ s then (n.factorial:ℝ) else 0) =
        ((n+1).factorial:ℝ) by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, hs, Nat.factorial_succ, Nat.cast_mul]] at hx
    exact hx

lemma particles_weight (s : Finset β) (N : ℕ) (u : ℝ) :
    (∑ n ∈ Finset.range N, (∑ w : Fin n → β,
      if particles w = s.val then u else 0) / (n.factorial:ℝ)) =
    if s.card < N then u else 0 := by
  have he (n : ℕ) : (∑ w : Fin n → β, if particles w = s.val then u else 0) /
      (n.factorial:ℝ) = if s.card = n then u else 0 := by
    by_cases hn : s.card = n
    · have hv : (∑ w : Fin n → β, if particles w = s.val then u else 0) =
          u * (∑ w : Fin n → β, if particles w = s.val then (1:ℝ) else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by split <;> simp
      rw [hv, particles_count s hn, mul_div_cancel_right₀ _ (by positivity), ite_eq_left hn]
    have ht (w : Fin n → β) : particles w ≠ s.val := by
      intro hh
      apply hn
      change s.val.card = n
      rw [← hh, particles_card]
    simp [ht, hn]
  simp_rw [he]
  simp

variable [Fintype α]

def encode (pack : α → Finset β) (g : α → ℂ) : Fock β :=
  fun _ => WithLp.toLp 2 fun w => ∑ i, if particles w = (pack i).val then g i else 0

omit [Fintype β] in
lemma encode_sym (pack : α → Finset β) (g : α → ℂ) : Fock.sym (encode pack g) :=
  fun _ => ⟨fun s => ∑ i, if s = (pack i).val then g i else 0, fun _ => rfl⟩

omit [Fintype β] in
lemma encode_apply {pack : α → Finset β} (hp : Function.Injective pack) (g : α → ℂ)
    (w : Fin n → β) {i : α} (hi : particles w = (pack i).val) :
    encode pack g n w = g i := by
  change (∑ j, if particles w = (pack j).val then g j else 0) = g i
  simp [hi, Finset.val_inj, hp.eq_iff]

omit [Fintype β] in
lemma encode_none {pack : α → Finset β} (g : α → ℂ)
    (w : Fin n → β) (hi : ∀ i, particles w ≠ (pack i).val) :
    encode pack g n w = 0 := by
  change (∑ j, if particles w = (pack j).val then g j else 0) = 0
  simp [hi]

theorem encode_form {pack : α → Finset β} (hp : Function.Injective pack)
    (g : α → ℂ) (N : ℕ) :
    Fock.form N (encode pack g) (encode pack g) =
      ∑ i, if (pack i).card < N then ‖g i‖^2 else 0 := by
  have hw (n : ℕ) (w : Fin n → β) :
      ‖encode pack g n w‖^2 =
      ∑ i, if particles w = (pack i).val then ‖g i‖^2 else 0 := by
    by_cases he : ∃ i, particles w = (pack i).val
    · obtain ⟨i,hi⟩ := he
      rw [encode_apply hp _ _ hi]
      simp [hi, Finset.val_inj, hp.eq_iff]
    push Not at he
    rw [encode_none g w he]
    simp [he]
  unfold Fock.form
  simp only [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, hw]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset α)),
    Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [Finset.sum_div] using particles_weight (pack i) N (‖g i‖^2)

variable {pack : α → Finset β}

theorem encode_upper (hp : Function.Injective pack) (g : α → ℂ) (N : ℕ) :
    Fock.form N (encode pack g) (encode pack g) ≤ ∑ i, ‖g i‖^2 := by
  rw [encode_form hp]
  exact Finset.sum_le_sum fun _ _ => by split <;> first | exact le_rfl | positivity

theorem encode_lower (hp : Function.Injective pack) {g : α → ℂ} {f : Fock β}
    (h : ∀ n (w : Fin n → β) i, particles w = (pack i).val → f n w = g i) :
    (∑ i, ‖g i‖^2) ≤ Fock.form (Fintype.card β + 1) f f := by
  have ht : Fock.form (Fintype.card β + 1) (encode pack g) (encode pack g) = ∑ i, ‖g i‖^2 := by
    rw [encode_form hp]
    exact Finset.sum_congr rfl fun _ _ => ite_eq_left
      (Nat.lt_succ_of_le (Finset.card_le_univ _))
  rw [← ht]
  simp only [Fock.form, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  by_cases he : ∃ i, particles w = (pack i).val
  · obtain ⟨i,hi⟩ := he
    rw [encode_apply hp g w hi, h n w i hi]
  push Not at he
  rw [encode_none g w he, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

/-- A family in which deleting any active label still gives a configuration. -/
structure Hereditary (pack : α → Finset β) (drop : β → α → α) : Prop where
  inj : Function.Injective pack
  erase : ∀ i, ∀ v ∈ pack i, pack (drop v i) = (pack i).erase v

def addLabel (pack : α → Finset β) (drop : β → α → α) (b : β → ℂ)
    (g : α → ℂ) : ℕ → α → ℂ
  | 0, i => g i
  | j+1, i => ((j+1:ℝ)⁻¹ : ℝ) • ∑ v ∈ pack i, b v * addLabel pack drop b g j (drop v i)

variable {drop : β → α → α}

omit [Fintype β] in
lemma label_power (h : Hereditary pack drop) (b : β → ℂ) (g : α → ℂ)
    (j n : ℕ) (w : Fin n → β) (i : α) (hi : particles w = (pack i).val) :
    Fock.power b j (encode pack g) n w = addLabel pack drop b g j i := by
  induction j generalizing n i with
  | zero => exact encode_apply h.inj g w hi
  | succ j ih =>
    cases n with
    | zero =>
      have h0 : pack i = ∅ := by
        apply Finset.card_eq_zero.mp
        change (pack i).val.card = 0
        rw [← hi, particles_card]
      simp [Fock.power, Fock.cre_zero, addLabel, h0]
    | succ n =>
      have he (u : Fin (n+1)) :
          w u ∈ pack i ∧ particles (u.removeNth w) = ((pack i).erase (w u)).val := by
        have hw := hi
        rw [particles_erase w u, add_comm, Multiset.add_singleton_eq_iff] at hw
        exact hw
      rw [Fock.power, Pi.smul_apply, PiLp.smul_apply, Fock.cre_succ,
        insert_one_apply, addLabel]
      congr 1
      calc
        _ = ∑ u, b (w u) * addLabel pack drop b g j (drop (w u) i) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [ih n _ (drop (w u) i) (by rw [h.erase _ _ (he u).1]; exact (he u).2)]
        _ = _ := by
          rw [← particles_sum (fun v => b v * addLabel pack drop b g j (drop v i)) w, hi]
          rfl

theorem label_bound (h : Hereditary pack drop) {a : β → ℂ} (ha : ∑ v, ‖a v‖^2 = 1)
    (g : α → ℂ) {c ε : ℝ} {k : ℕ}
    (hs : Fock.Saving a c k ε (encode pack g)) (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (c^2 + 1)^k * ε ≤ 1) :
    (∑ i, ‖∑ j ∈ Finset.range (k+1), addLabel pack drop (c • a) g j i‖^2) ≤
      2 * Real.exp (c^2) * ∑ i, ‖g i‖^2 := by
  apply le_trans _ (Fock.series_of_saving ha (encode_sym pack g)
    (encode_upper h.inj g) hs hk he he' hsmall (Fintype.card β+1))
  apply encode_lower h.inj
  intro n w i hi
  simp [Fock.series, Finset.sum_apply, label_power h _ g _ n w i hi]

end
end Seven
end

-- SieveRecurrence
section
open Filter Finset
namespace Seven
noncomputable section

def poissonTerm (B : ℝ) (i : ℕ) : ℝ := B^i / (i.factorial:ℝ)
def poissonSum (B : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, poissonTerm B i

variable {B D : ℝ} {k : ℕ}

lemma poisson_zero (B : ℝ) : poissonTerm B 0 = 1 := by simp [poissonTerm]

lemma poisson_next (B : ℝ) (i : ℕ) :
    (i+1:ℝ) * poissonTerm B (i+1) = B * poissonTerm B i := by
  unfold poissonTerm
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

lemma poisson_pos (hB : 0 ≤ B) (i : ℕ) : 0 ≤ poissonTerm B i := by
  unfold poissonTerm
  positivity

lemma poisson_up (hB : 0 ≤ B) (n : ℕ) : poissonSum B n ≤ Real.exp B :=
  Real.sum_le_exp_of_nonneg hB n

lemma poisson_step (hB : 0 ≤ B) (n : ℕ) :
    B * poissonSum B n + 1 ≤ (n+1:ℝ) * poissonSum B (n+1) := by
  unfold poissonSum
  rw [sum_range_succ' _ n, poisson_zero, mul_add, mul_one]
  apply add_le_add _ (by simp)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← poisson_next]
  exact mul_le_mul_of_nonneg_right (by gcongr; exact (mem_range.mp hi).le) (poisson_pos hB _)

lemma poisson_first (hB : 0 ≤ B) (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ) * poissonTerm B i) ≤ B * Real.exp B := by
  cases n with
  | zero => simpa using mul_nonneg hB (Real.exp_pos B).le
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ, poisson_next, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (poisson_up hB n) hB

lemma poisson_truncate (hB : 0 ≤ B) (k n : ℕ) :
    (k+1:ℝ) * poissonSum B n ≤ (k+1:ℝ) * poissonSum B (k+1) + B * Real.exp B := by
  let f (i : ℕ) := (k+1:ℝ) * poissonTerm B i
  have hh : (∑ i ∈ range n, if i < k+1 then f i else 0) ≤ (k+1:ℝ) * poissonSum B (k+1) := by
    rw [← sum_filter, poissonSum, mul_sum]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun i _ _ => mul_nonneg (by positivity) (poisson_pos hB i))
  apply le_trans _ (add_le_add hh (poisson_first hB n))
  rw [poissonSum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (poisson_pos hB i))
  · next hi =>
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt hi) (poisson_pos hB i)

theorem poisson_lower (hB : 0 ≤ B) (hk : 2*B ≤ k+1) :
    Real.exp B / 2 ≤ poissonSum B (k+1) := by
  have hlim : HasSum (poissonTerm B) (Real.exp B) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp B
  have he := le_of_tendsto ((tendsto_const_nhds (x := (k+1:ℝ))).mul
    hlim.tendsto_sum_nat) (Eventually.of_forall fun n => poisson_truncate hB k n)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k+1:ℝ))
  linarith only [he, mul_le_mul_of_nonneg_right hk (Real.exp_pos B).le]

lemma poisson_recur (hB : 0 ≤ B) (hD : 0 ≤ D) {x : ℕ → ℝ}
    (h : ∀ i < k, B * x i ≤ (i+1:ℝ) * x (i+1) + D) (j : ℕ) (hj : j ≤ k) :
    poissonTerm B j * x 0 ≤ x j + D * poissonSum B j := by
  induction j with
  | zero => simp [poisson_zero, poissonSum]
  | succ j ih =>
    have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) hB
    have h2 := mul_le_mul_of_nonneg_left (poisson_step hB j) hD
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j+1:ℝ))
    rw [← mul_assoc, poisson_next]
    linarith only [h1, h2, h j (by omega)]

theorem sieve_recur (hB : 0 ≤ B) (hD : 0 ≤ D) (hk : 2*B ≤ k+1)
    {x : ℕ → ℝ} (hx : 0 ≤ x 0)
    (h : ∀ i < k, B * x i ≤ (i+1:ℝ) * x (i+1) + D) :
    Real.exp B / 2 * x 0 ≤ (∑ i ∈ range (k+1), x i) + (k+1:ℝ) * D * Real.exp B := by
  apply le_trans (mul_le_mul_of_nonneg_right (poisson_lower hB hk) hx)
  rw [poissonSum, sum_mul]
  have hh := sum_le_sum (s := range (k+1)) fun i hi =>
    (poisson_recur hB hD h i (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (poisson_up hB i) hD))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, Nat.cast_succ, ← mul_assoc] at hh
  exact hh

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma series_norm (hB : 0 ≤ B) {g : ℕ → E} {u : E}
    (hk : 2*B ≤ k+1)
    (h : ∀ j ≤ k, ‖∑ i ∈ range (j+1), g i‖^2 ≤ 2 * Real.exp B * ‖g 0‖^2)
    (hx : ⟪g 0,u⟫_ℝ = ‖g 0‖^2)
    {A V : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ V)
    (hs : 6 * (k+1:ℝ) * A * Real.exp B ≤ 1)
    (hre : ∀ i < k, B * ⟪g i,u⟫_ℝ ≤ (i+1:ℝ) * ⟪g (i+1),u⟫_ℝ +
      ‖g i‖ * (A * ‖u‖ + 2 * Real.sqrt B * V)) :
    Real.sqrt (Real.exp B) * ‖g 0‖ ≤ 4 * ‖u‖ +
      12 * (k+1:ℝ) * Real.exp B * Real.sqrt B * V := by
  let r := Real.sqrt (Real.exp B)
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.exp_pos _)
  have hr2 : r^2 = Real.exp B := Real.sq_sqrt (Real.exp_pos _).le
  have hp (j : ℕ) (hj : j ≤ k) :
      ‖∑ i ∈ range (j+1), g i‖ ≤ 3/2 * r * ‖g 0‖ := by
    refine le_of_sq_le_sq ((h j hj).trans ?_) (by positivity)
    rw [mul_pow, mul_pow, hr2]
    gcongr
    norm_num
  have hq (i : ℕ) (hi : i < k) : ‖g i‖ ≤ 3 * r * ‖g 0‖ := by
    have ht : ‖∑ j ∈ range i, g j‖ ≤ 3/2 * r * ‖g 0‖ := by
      cases i with
      | zero => rw [range_zero, sum_empty, norm_zero]; positivity
      | succ i => exact hp i (by omega)
    have hy := (norm_sub_le _ _).trans (add_le_add (hp i hi.le) ht)
    rw [sum_range_succ, add_sub_cancel_left] at hy
    linarith only [hy]
  by_cases hz : g 0 = 0
  · rw [hz, norm_zero, mul_zero]
    positivity
  let D := 3 * r * ‖g 0‖ * (A * ‖u‖ + 2 * Real.sqrt B * V)
  have hb : (∑ i ∈ range (k+1), ⟪g i,u⟫_ℝ) ≤ 3/2 * r * ‖g 0‖ * ‖u‖ := by
    rw [← sum_inner]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hp k le_rfl)
      (norm_nonneg _))
  have he := sieve_recur hB (show 0 ≤ D by unfold D; positivity) hk
    (x := fun i => ⟪g i,u⟫_ℝ) (by rw [hx]; positivity)
    (fun i hi => (hre i hi).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hq i hi) (by positivity))))
  rw [hx] at he
  have hs' := mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ r * ‖g 0‖ * ‖u‖)
  apply le_of_mul_le_mul_left _ (show 0 < r * ‖g 0‖ from mul_pos hr (norm_pos_iff.mpr hz))
  change r * ‖g 0‖ * (r * ‖g 0‖) ≤ _
  rw [← sq, mul_pow, hr2]
  dsimp only [D] at he
  linarith only [he, hs', hb]

set_option maxHeartbeats 600000 in
theorem random_sieve_coercive (hB : 0 ≤ B) {g : ℕ → E} {u : E}
    (hk : 2*B ≤ k+1)
    (h : ∀ j ≤ k, ‖∑ i ∈ range (j+1), g i‖^2 ≤ 2 * Real.exp B * ‖g 0‖^2)
    (hx : ⟪g 0,u⟫_ℝ = ‖g 0‖^2)
    {A V : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ V)
    (hs : 6 * (k+1:ℝ) * A * Real.exp B ≤ 1)
    (hre : ∀ i < k, B * ⟪g i,u⟫_ℝ ≤ (i+1:ℝ) * ⟪g (i+1),u⟫_ℝ +
      ‖g i‖ * (A * ‖u‖ + 2 * Real.sqrt B * V)) :
    ‖u‖^2 / 2 ≤ ‖u‖^2 + 10 * (k+1:ℝ)^2 * Real.exp (2*B) * (1+B) * V^2 -
      Real.exp B / 64 * ‖g 0‖^2 := by
  have h1 := pow_le_pow_left₀ (by positivity) (series_norm hB hk h hx hA hv hs hre) 2
  have h2 := sq_nonneg (4 * ‖u‖ - 12 * (k+1:ℝ) * Real.exp B * Real.sqrt B * V)
  have h3 : Real.exp B * ‖g 0‖^2 ≤
      32 * ‖u‖^2 + 288 * (k+1:ℝ)^2 * Real.exp B ^ 2 * B * V^2 := by
    rw [mul_pow, Real.sq_sqrt (Real.exp_pos B).le] at h1
    have he := add_le_add h1 h2
    ring_nf at he
    rw [Real.sq_sqrt hB] at he
    linarith only [he]
  rw [two_mul B, Real.exp_add]
  linarith only [h3, show 0 ≤ (k+1:ℝ)^2 * Real.exp B ^ 2 * B * V^2 by positivity,
    show 0 ≤ (k+1:ℝ)^2 * Real.exp B ^ 2 * V^2 by positivity]

end
end Seven
end

-- MaskCharacters
section
open scoped InnerProductSpace ComplexConjugate
open Function
namespace Seven
noncomputable section

variable {ι β Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [AddCommGroup Γ] [Fintype Γ]

def maskLabel (a : β → ℂ) (χ : β → AddChar Γ ℂ) (d : Γ) (v : β) : ℂ :=
  a v * χ v d

def maskCoord (a : β → ℂ) (χ : β → AddChar Γ ℂ) (d : Γ) (i : ι) :
    MaskSpace ι β →ₗ[ℝ] MaskSpace ι β :=
  maskKernel i (maskLabel a χ d) (maskLabel a χ d)

def maskFrequency (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ) (w : ι → β) : AddChar Γ ℂ :=
  κ + ∑ i, χ (w i)

def maskModulation (ι : Type*) [Fintype ι]
    (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ) (d : Γ) :
    MaskSpace ι β →ₗ[ℝ] MaskSpace ι β :=
  let M : MaskSpace ι β →ₗ[ℂ] MaskSpace ι β := {
    toFun := fun f => WithLp.toLp 2 fun w => maskFrequency χ κ w d * f w
    map_add' := fun _ _ => PiLp.ext fun _ => mul_add _ _ _
    map_smul' := fun _ _ => PiLp.ext fun _ => mul_left_comm _ _ _ }
  M.restrictScalars ℝ

omit [DecidableEq ι] [Fintype β] [Fintype Γ] in
lemma mask_modulation_apply (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ) (d : Γ)
    (f : MaskSpace ι β) (w : ι → β) :
    maskModulation ι χ κ d f w = maskFrequency χ κ w d * f w := rfl

lemma mask_label_dot (a : β → ℂ) (χ : β → AddChar Γ ℂ) (d e : Γ) :
    (∑ v, conj (maskLabel a χ d v) * maskLabel a χ e v) =
      ∑ v, ((‖a v‖ ^ 2 : ℝ) : ℂ) * χ v (e - d) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [maskLabel, maskLabel, map_mul, AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ac_rfl

lemma mask_label_norm {a : β → ℂ} (ha : ∑ v, ‖a v‖^2 = 1)
    (χ : β → AddChar Γ ℂ) (d : Γ) :
    ∑ v, conj (maskLabel a χ d v) * maskLabel a χ d v = 1 := by
  rw [mask_label_dot]
  simpa [Complex.ofReal_sum] using congrArg Complex.ofReal ha

lemma mask_modulation_norm (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ) (d : Γ)
    (f : MaskSpace ι β) : ‖maskModulation ι χ κ d f‖ = ‖f‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq f]
  simp only [mask_modulation_apply, norm_mul, AddChar.norm_apply, one_mul]

omit [Fintype Γ] in
lemma mask_modulation_inner (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ) (d : Γ)
    (f : MaskSpace ι β) :
    (∑ w, ‖f w‖ ^ 2 * (maskFrequency χ κ w d).re) = ⟪f, maskModulation ι χ κ d f⟫_ℝ := by
  simp only [PiLp.inner_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex,
    mask_modulation_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]

omit [Fintype β] [Fintype Γ] in
lemma mask_frequency_update (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ)
    (w : ι → β) (i : ι) (v : β) :
    maskFrequency χ κ (update w i v) + χ (w i) = maskFrequency χ κ w + χ v := by
  have hu : ∑ j ∈ Finset.univ.erase i, χ (update w i v j) =
      ∑ j ∈ Finset.univ.erase i, χ (w j) :=
    Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [maskFrequency, maskFrequency,
    ← Finset.sum_erase_add _ (fun j => χ (update w i v j)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => χ (w j)) (Finset.mem_univ i), update_self, hu]
  abel

lemma mask_coord_shift (a : β → ℂ) (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ) (d e : Γ)
    (i : ι) (f : MaskSpace ι β) :
    maskCoord a χ (d + e) i (maskModulation ι χ κ d f) =
      maskModulation ι χ κ d (maskCoord a χ e i f) := by
  apply PiLp.ext
  intro w
  simp only [maskCoord, mask_kernel_apply, mask_modulation_apply, maskLabel,
    AddChar.map_add_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he := congrArg (fun ψ : AddChar Γ ℂ => ψ d) (mask_frequency_update χ κ w i v)
  simp only [AddChar.add_apply] at he
  have hv : χ v d * conj (χ v d) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
    simp
  calc
    _ = (maskFrequency χ κ (update w i v) d * χ (w i) d) * conj (χ v d) *
        (a (w i) * χ (w i) e * (conj (a v) * conj (χ v e) * f (update w i v))) := by ring
    _ = _ := by rw [he, mul_assoc (maskFrequency χ κ w d), hv, mul_one]

theorem mask_tensor_coordinates (ι : Type*) [Fintype ι] [DecidableEq ι]
    {a : β → ℂ} (ha : ∑ v, ‖a v‖^2 = 1) (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ)
    {D : Finset Γ} {δ : ℝ}
    (hδ : ∀ d ∈ D, ∀ e ∈ D, d ≠ e →
      ‖∑ v, ((‖a v‖ ^ 2 : ℝ) : ℂ) * χ v (e - d)‖ ≤ δ) :
    MaskCoordinates (maskCoord a χ) (maskModulation ι χ κ) D δ where
  plane d i := mask_kernel_plane i (mask_label_norm ha χ d)
  commute d e i j hij := mask_kernel_commute hij _ _ _ _
  pair d hd e he hde i := mask_kernel_pair i (mask_label_norm ha χ d) (mask_label_norm ha χ e)
    (by rw [mask_label_dot]; exact hδ d hd e he hde)
  isometry := mask_modulation_norm χ κ
  shift := mask_coord_shift a χ κ


/-- Tail estimate in a full tensor fibre, with the normalization of the label
probabilities incorporated into the one-particle vector. -/
theorem mask_tensor_tail [DecidableEq Γ] {α : Type*} {s : Finset α} {x : α → Γ} {k : ℕ}
    {a : β → ℂ} (ha : ∑ v, ‖a v‖^2 = 1) (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hang : ∀ d ∈ insert 0 (maskOff s x k), ∀ e ∈ insert 0 (maskOff s x k), d ≠ e →
      ‖∑ v, ((‖a v‖ ^ 2 : ℝ) : ℂ) * χ v (e - d)‖ ≤ δ)
    (l : List ι) (hl : l.Nodup) {f : MaskSpace ι β} (hf : maskAny (maskCoord a χ 0) l f = f)
    {C ρ : ℝ} (hρ : 0 < ρ) (hC : maskCount s x k 0 ≤ C)
    (hoff : ∀ d ≠ 0, ρ * maskCount s x k d ≤ C)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ^ (2*k) * (∑ w, if τ ≤ ‖∑ i ∈ s, maskFrequency χ κ w (x i)‖ then ‖f w‖ ^ 2 else 0) ≤
      (C * (1 + l.length * (1 + (s.card : ℝ) ^ (2*k) * δ) / ρ)
         + 2 * l.length * δ * (s.card : ℝ) ^ (2*k)) * ‖f‖ ^ 2 :=
  mask_low_tail (mask_tensor_coordinates ι ha χ κ hang) hδ l hl hf (fun w => ‖f w‖ ^ 2)
    (fun _ => sq_nonneg _) (EuclideanSpace.norm_sq_eq f).symm (maskFrequency χ κ)
    (fun d _ => mask_modulation_inner χ κ d f) hρ hC hoff hτ

end
end Seven
end

-- SieveLabel
section
open scoped Classical BigOperators
namespace Seven
noncomputable section

variable {P Γ : Type*} [AddCommGroup Γ]
    (F : P → Type*) [∀ p, AddCommGroup (F p)]

/-- Labels retain the modulus even when two lifted characters agree. -/
abbrev SieveLabel := Σ p : P, {χ : AddChar (F p) ℂ // χ ≠ 0}

def sieveLift (π : ∀ p, Γ →+ F p) (v : SieveLabel F) : AddChar Γ ℂ :=
  v.2.val.compAddMonoidHom (π v.1)

variable [∀ p, Fintype (F p)]

def sieveW (p : P) : ℝ := ((Fintype.card (F p) : ℝ) - 1)⁻¹

variable [Fintype P]

def sieveB : ℝ := ∑ p, sieveW F p

def sieveAmplitude (v : SieveLabel F) : ℂ :=
  ((sieveW F v.1 / Real.sqrt (sieveB F) : ℝ) : ℂ)

lemma sieve_amplitude_sq (hB : 0 < sieveB F) (v : SieveLabel F) :
    ‖sieveAmplitude F v‖ ^ 2 = sieveW F v.1 ^ 2 / sieveB F := by
  rw [sieveAmplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hB.le]

lemma sieve_nonzero_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G) : (∑ χ : {ψ : AddChar G ℂ // ψ ≠ 0}, χ.val g) =
      if g = 0 then (Fintype.card G : ℂ) - 1 else -1 := by
  have hs := Finset.sum_subtype (p := fun ψ : AddChar G ℂ => ψ ≠ 0) (F := inferInstance)
    (Finset.univ.erase 0) (by simp) (fun ψ => ψ g)
  have h := Finset.sum_erase_add Finset.univ (fun ψ : AddChar G ℂ => ψ g) (Finset.mem_univ 0)
  rw [hs, AddChar.zero_apply, AddChar.sum_apply_eq_ite] at h
  split_ifs at * <;> simpa using eq_sub_iff_add_eq.mpr h

variable [∀ p, Nontrivial (F p)]

omit [Fintype P] [∀ p, AddCommGroup (F p)] in
lemma sieve_size_pos (p : P) : 0 < (Fintype.card (F p) : ℝ) - 1 := by
  rw [sub_pos]
  exact_mod_cast Fintype.one_lt_card (α := F p)

omit [Fintype P] [∀ p, AddCommGroup (F p)] in
lemma sieve_w_pos (p : P) : 0 < sieveW F p := inv_pos.mpr (sieve_size_pos F p)

omit [∀ p, AddCommGroup (F p)] in
lemma sieve_b_pos [Nonempty P] : 0 < sieveB F :=
  Finset.sum_pos (fun p _ => sieve_w_pos F p) Finset.univ_nonempty

omit [Fintype P] in
lemma sieve_card (p : P) :
    (Fintype.card {χ : AddChar (F p) ℂ // χ ≠ 0} : ℝ) = (Fintype.card (F p) : ℝ) - 1 := by
  rw [Fintype.card_subtype_compl (fun χ : AddChar (F p) ℂ => χ = 0),
    Fintype.card_subtype_eq, AddChar.card_eq, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

omit [Fintype P] [∀ p, AddCommGroup (F p)] in
lemma sieve_weight_id (p : P) :
    ((Fintype.card (F p) : ℝ) - 1) * sieveW F p ^ 2 = sieveW F p := by
  rw [sq, ← mul_assoc, sieveW, mul_inv_cancel₀ (sieve_size_pos F p).ne', one_mul]

theorem sieve_amplitude_norm (hB : 0 < sieveB F) :
    (∑ v, ‖sieveAmplitude F v‖ ^ 2) = 1 := by
  simp_rw [sieve_amplitude_sq F hB]
  rw [← Finset.sum_div, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sieve_card, sieve_weight_id]
  exact div_self hB.ne'


def sieveBad (π : ∀ p, Γ →+ F p) (g : Γ) : Finset P :=
  Finset.univ.filter fun p => π p g = 0

/-- A bad modulus costs one full reciprocal, all other moduli contribute
the negative square of that reciprocal. -/
theorem sieve_character_formula (π : ∀ p, Γ →+ F p) (g : Γ) (hB : 0 < sieveB F) :
    (∑ v, ((‖sieveAmplitude F v‖ ^ 2 : ℝ) : ℂ) * sieveLift F π v g) =
      (((∑ p, if π p g = 0 then sieveW F p else -(sieveW F p ^ 2)) / sieveB F : ℝ) : ℂ) := by
  rw [Fintype.sum_sigma, Finset.sum_div, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [sieve_amplitude_sq F hB, sieveLift, AddChar.compAddMonoidHom_apply,
    ← Finset.mul_sum]
  have hsum := sieve_nonzero_sum (π p g)
  rw [hsum]
  split
  · have hw := sieve_weight_id F p
    rw [mul_comm] at hw
    rw [Complex.ofReal_div, Complex.ofReal_div, div_mul_eq_mul_div,
      ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, hw]
  · simp [neg_div]

theorem sieve_character_bound (π : ∀ p, Γ →+ F p) (g : Γ) (hB : 0 < sieveB F)
    {R : ℝ} (hR : ∀ p, sieveW F p ≤ R) :
    ‖∑ v, ((‖sieveAmplitude F v‖ ^ 2 : ℝ) : ℂ) * sieveLift F π v g‖ ≤
      ((sieveBad F π g).card * R + R * sieveB F) / sieveB F := by
  rw [sieve_character_formula F π g hB, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hB]
  apply div_le_div_of_nonneg_right _ hB.le
  calc
    _ ≤ ∑ p, ((if π p g = 0 then R else 0) + R * sieveW F p) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have hp := sieve_w_pos F p
      have hr := hp.trans_le (hR p)
      split
      · rw [abs_of_pos hp]
        exact (hR p).trans (le_add_of_nonneg_right (mul_nonneg hr.le hp.le))
      · rw [abs_neg, abs_of_nonneg (sq_nonneg _), zero_add, sq]
        exact mul_le_mul_of_nonneg_right (hR p) hp.le
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      rfl

end
end Seven
end

-- SieveRows
section
open scoped Classical InnerProductSpace
open Finset Function
namespace Seven
noncomputable section
section RowFirst

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)]

abbrev SieveRow := (p : P) → AddChar (F p) ℂ
abbrev SieveSpace := EuclideanSpace ℂ (SieveRow F)

def rowDrop (v : SieveLabel F) (x : SieveRow F) : SieveRow F :=
  update x v.1 0

variable [Fintype P] [∀ p, Fintype (F p)]

def rowPack (x : SieveRow F) : Finset (SieveLabel F) :=
  univ.filter (fun v => x v.1 = v.2.val)

def rowActive (x : SieveRow F) : Finset P := univ.filter fun p => x p ≠ 0

lemma mem_pack (x : SieveRow F) (v : SieveLabel F) :
    v ∈ rowPack F x ↔ x v.1 = v.2.val := by simp [rowPack]

omit [∀ p, Fintype (F p)] in
lemma mem_active (x : SieveRow F) (p : P) :
    p ∈ rowActive F x ↔ x p ≠ 0 := by simp [rowActive]

lemma row_label_eq {x : SieveRow F} {u v : SieveLabel F} (hu : u ∈ rowPack F x)
    (hv : v ∈ rowPack F x) (he : u.1 = v.1) : u = v := by
  obtain ⟨p,χ⟩ := u
  obtain ⟨r,ψ⟩ := v
  change p = r at he
  subst r
  have hx : χ.val = ψ.val := ((mem_pack F _ _).mp hu).symm.trans ((mem_pack F _ _).mp hv)
  rw [Subtype.ext hx]

lemma row_pack_hereditary : Hereditary (rowPack F) (rowDrop F) := by
  constructor
  · intro x y h
    funext p
    by_cases hx : x p = 0
    · by_cases hy : y p = 0
      · rw [hx,hy]
      have hm : (⟨p,y p,hy⟩ : SieveLabel F) ∈ rowPack F x := by
        rw [h]; exact (mem_pack F _ _).mpr rfl
      exact (mem_pack F _ _).mp hm
    have hm : (⟨p,x p,hx⟩ : SieveLabel F) ∈ rowPack F y := by
      rw [← h]; exact (mem_pack F _ _).mpr rfl
    exact ((mem_pack F _ _).mp hm).symm
  intro x v hv
  let : DecidableEq (SieveLabel F) := fun _ _ => Classical.propDecidable _
  ext u
  rw [mem_pack, mem_erase, rowDrop]
  by_cases he : u.1 = v.1
  · have hs : update x v.1 0 u.1 = 0 := by rw [he]; simp
    rw [hs]
    exact iff_of_false u.2.property.symm (fun hu => hu.1 (row_label_eq F hu.2 hv he))
  rw [update_of_ne he, mem_pack]
  exact iff_and_self.mpr (fun _ e => he (congrArg Sigma.fst e))

lemma row_pack_image (x : SieveRow F) :
    (rowPack F x).image Sigma.fst = rowActive F x := by
  ext p
  rw [mem_image, mem_active]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [(mem_pack F _ _).mp hv]
    exact v.2.property
  intro hp
  exact ⟨⟨p,x p,hp⟩,(mem_pack F _ _).mpr rfl,rfl⟩

lemma row_pack_inj (x : SieveRow F) : Set.InjOn Sigma.fst (rowPack F x : Set (SieveLabel F)) :=
  fun _ hu _ hv => row_label_eq F hu hv

lemma row_pack_card (x : SieveRow F) : (rowPack F x).card = (rowActive F x).card := by
  rw [← row_pack_image, card_image_of_injOn (row_pack_inj F x)]

lemma row_pack_sum {M : Type*} [AddCommMonoid M] (x : SieveRow F) (g : P → M) :
    ∑ v ∈ rowPack F x, g v.1 = ∑ p ∈ rowActive F x, g p := by
  rw [← row_pack_image, sum_image (row_pack_inj F x)]

def rowAmplitude (v : SieveLabel F) : ℂ := -(sieveW F v.1 : ℂ)

lemma row_amplitude_eq (hB : 0 < sieveB F) :
    rowAmplitude F = (-Real.sqrt (sieveB F)) • sieveAmplitude F := by
  funext v
  rw [Pi.smul_apply, Complex.real_smul, rowAmplitude, sieveAmplitude, ← Complex.ofReal_mul,
    neg_mul, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hB).ne', Complex.ofReal_neg]

def rowExpansion (f : SieveSpace F) (j : ℕ) : SieveSpace F :=
  WithLp.toLp 2 (addLabel (rowPack F) (rowDrop F) (rowAmplitude F) f j)

lemma row_start (f : SieveSpace F) : rowExpansion F f 0 = f := by rfl

lemma row_step (f : SieveSpace F) (j : ℕ) (x : SieveRow F) :
    rowExpansion F f (j+1) x =
      (j+1:ℝ)⁻¹ • ∑ p ∈ rowActive F x, -(sieveW F p : ℂ) * rowExpansion F f j (update x p 0) := by
  rw [← row_pack_sum]
  rfl

lemma row_height (f : SieveSpace F) {H : ℕ}
    (hf : ∀ x, f x ≠ 0 → (rowActive F x).card ≤ H) (j : ℕ)
    (x : SieveRow F) (hx : rowExpansion F f j x ≠ 0) :
    (rowActive F x).card ≤ H + j := by
  induction j generalizing x with
  | zero => exact hf x hx
  | succ j ih =>
    rw [row_step] at hx
    by_contra! h
    apply hx
    rw [sum_eq_zero, smul_zero]
    intro p hp
    have hs : rowActive F (update x p 0) = (rowActive F x).erase p := by
      ext r
      by_cases hr : r = p
      · simp [hr, mem_active]
      simp [mem_active, hr]
    have hz : rowExpansion F f j (update x p 0) = 0 := by
      by_contra hne
      have hh := ih _ hne
      rw [hs, card_erase_of_mem hp] at hh
      omega
    rw [hz, mul_zero]

variable [∀ p, Nontrivial (F p)]

theorem row_norm (f : SieveSpace F) {k : ℕ} {ε : ℝ}
    (hB : 0 < sieveB F)
    (hs : Fock.Saving (sieveAmplitude F) (-Real.sqrt (sieveB F)) k ε (encode (rowPack F) f))
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (sieveB F + 1)^k * ε ≤ 1) (j : ℕ) (hj : j ≤ k) :
    ‖∑ i ∈ range (j+1), rowExpansion F f i‖^2 ≤ 2 * Real.exp (sieveB F) * ‖f‖^2 := by
  cases j with
  | zero =>
    rw [sum_range_one, row_start]
    apply le_mul_of_one_le_left (sq_nonneg _)
    linarith [Real.add_one_le_exp (sieveB F)]
  | succ j =>
    have hs' : Fock.Saving (sieveAmplitude F) (-Real.sqrt (sieveB F)) (j+1) ε
        (encode (rowPack F) f) := fun n m hm hm' => hs n m hm (hm'.trans hj)
    have hh : ((↑(j+1:ℕ):ℝ)+1)^2 * ((-Real.sqrt (sieveB F))^2 + 1)^(j+1) * ε ≤ 1 := by
      rw [neg_sq, Real.sq_sqrt hB.le]
      apply le_trans _ hsmall
      gcongr
      linarith
    have hh' := label_bound (row_pack_hereditary F) (sieve_amplitude_norm F hB)
      f hs' (by omega) he he' hh
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq f]
    rw [neg_sq, Real.sq_sqrt hB.le, ← row_amplitude_eq F hB] at hh'
    simpa [rowExpansion] using hh'

omit [∀ p, AddCommGroup (F p)] [Fintype P] in
lemma row_weight_le (p : P) : sieveW F p ≤ 1 := by
  unfold sieveW
  apply inv_le_one_of_one_le₀
  have ht : (2:ℝ) ≤ Fintype.card (F p) := by
    exact_mod_cast Fintype.one_lt_card (α := F p)
  linarith

omit [∀ p, AddCommGroup (F p)] [Fintype P] in
lemma row_weight_sq (p : P) :
    sieveW F p ^ 2 * (Fintype.card (F p) : ℝ) ≤ 2 * sieveW F p := by
  have hp := (sieve_w_pos F p).le
  have hs := mul_le_of_le_one_left hp (row_weight_le F p)
  linarith only [sieve_weight_id F p,hs]

end RowFirst

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)]

def rowSwap (p : P) : (SieveRow F × AddChar (F p) ℂ) ≃ (SieveRow F × AddChar (F p) ℂ) where
  toFun z := (update z.1 p z.2,z.1 p)
  invFun z := (update z.1 p z.2,z.1 p)
  left_inv z := by simp
  right_inv z := by simp

variable [Fintype P] [∀ p, Fintype (F p)]

lemma row_sum_swap (p : P) (g : SieveRow F → AddChar (F p) ℂ → ℝ) :
    (∑ x, ∑ v, g (update x p v) (x p)) = ∑ x, ∑ v, g x v := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (rowSwap F p) _ _ fun _ => rfl

def rowBase (p : P) (g : SieveSpace F) : SieveSpace F :=
  WithLp.toLp 2 fun x => g (update x p 0)

def rowMean (p : P) (u : SieveSpace F) : SieveSpace F :=
  WithLp.toLp 2 fun x =>
    (Fintype.card (F p) : ℝ)⁻¹ • ∑ v : AddChar (F p) ℂ, u (update x p v)

def rowCut (φ : SieveRow F → ℝ) (u : SieveSpace F) : SieveSpace F :=
  WithLp.toLp 2 fun x => φ x • u x

omit [Fintype P] [∀ p, Fintype (F p)] in
lemma rowBase_apply (p : P) (g : SieveSpace F) (x : SieveRow F) :
    rowBase F p g x = g (update x p 0) := rfl

omit [Fintype P] in
lemma rowMean_apply (p : P) (u : SieveSpace F) (x : SieveRow F) :
    rowMean F p u x =
      (Fintype.card (F p) : ℝ)⁻¹ • ∑ v : AddChar (F p) ℂ, u (update x p v) := rfl

omit [Fintype P] [∀ p, Fintype (F p)] in
lemma rowCut_apply (φ : SieveRow F → ℝ) (u : SieveSpace F) (x : SieveRow F) :
    rowCut F φ u x = φ x • u x := rfl

lemma row_base_sq (p : P) (g : SieveSpace F) :
    ‖rowBase F p g‖^2 ≤ (Fintype.card (F p) : ℝ) * ‖g‖^2 := by
  have h := row_sum_swap F p (fun x _ => ‖g x‖^2)
  simp only [sum_const, card_univ, nsmul_eq_mul, AddChar.card_eq, ← mul_sum] at h
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq g, ← h]
  exact sum_le_sum fun x _ => single_le_sum
    (f := fun v => ‖g (update x p v)‖^2) (fun _ _ => sq_nonneg _) (mem_univ 0)

lemma row_base_inner (p : P) (g u : SieveSpace F) :
    ⟪rowBase F p g,u⟫_ℝ = ⟪rowBase F p g,rowMean F p u⟫_ℝ := by
  have h := row_sum_swap F p (fun x _ => ⟪g (update x p 0),u x⟫_ℝ)
  simp only [update_idem, sum_const, card_univ, nsmul_eq_mul, AddChar.card_eq, ← mul_sum] at h
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [rowBase_apply, rowMean_apply, real_inner_smul_right, inner_sum, ← mul_sum]
  rw [h, inv_mul_cancel_left₀ (by positivity)]

lemma row_base_cut (p : P) (g u : SieveSpace F) (φ : SieveRow F → ℝ)
    (hφ : ∀ x, g (update x p 0) ≠ 0 → φ x = 1) :
    ⟪rowBase F p g,u⟫_ℝ = ⟪rowBase F p g,rowCut F φ (rowMean F p u)⟫_ℝ := by
  rw [row_base_inner, PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [rowBase_apply, rowCut_apply]
  by_cases hx : g (update x p 0) = 0
  · rw [hx, inner_zero_left, inner_zero_left]
  rw [hφ x hx, one_smul]

def usedMass (x : SieveRow F) := ∑ p ∈ rowActive F x, sieveW F p

lemma row_defect (f : SieveSpace F) (j : ℕ) :
    sieveB F • rowExpansion F f j =
      (j+1:ℝ) • rowExpansion F f (j+1) + rowCut F (usedMass F) (rowExpansion F f j) +
        ∑ p, sieveW F p • rowBase F p (rowExpansion F f j) := by
  apply PiLp.ext
  intro x
  have hw : (∑ p, sieveW F p • (rowExpansion F f j (update x p 0))) =
      (∑ p ∈ rowActive F x, sieveW F p • (rowExpansion F f j (update x p 0))) +
        (sieveB F - usedMass F x) • rowExpansion F f j x := by
    rw [← sum_add_sum_compl (rowActive F x), sieveB, usedMass,
      ← sum_add_sum_compl (rowActive F x) (sieveW F), add_sub_cancel_left, Finset.sum_smul]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hz : x p = 0 := by simpa [mem_active] using hp
    rw [← hz, update_eq_self]
  simp only [PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, rowBase_apply,
    rowCut_apply, row_step]
  rw [smul_inv_smul₀ (by positivity : (j+1:ℝ) ≠ 0), hw, sub_smul]
  simp only [neg_mul, sum_neg_distrib, Complex.real_smul]
  abel

variable [∀ p, Nontrivial (F p)]

omit [∀ p, Nontrivial (F p)] in
lemma row_smul_inner (x y : SieveSpace F) (r : ℝ) : ⟪r • x,y⟫_ℝ = r * ⟪x,y⟫_ℝ :=
  real_inner_smul_left x y r

lemma row_penalty (u g : SieveSpace F) (φ : P → SieveRow F → ℝ)
    (hφ : ∀ p x, g (update x p 0) ≠ 0 → φ p x = 1) :
    ⟪∑ p, sieveW F p • rowBase F p g, u⟫_ℝ ≤
      ‖g‖ * (2 * Real.sqrt (sieveB F) *
        Real.sqrt (∑ p, ‖rowCut F (φ p) (rowMean F p u)‖^2)) := by
  let X (p : P) := sieveW F p * ‖rowBase F p g‖
  let Y (p : P) := ‖rowCut F (φ p) (rowMean F p u)‖
  have hb : 0 ≤ sieveB F := sum_nonneg fun p _ => (sieve_w_pos F p).le
  have hx : ∑ p, X p ^ 2 ≤ 4 * sieveB F * ‖g‖^2 := by
    rw [sieveB, mul_sum, sum_mul]
    refine sum_le_sum fun p _ => ?_
    dsimp only [X]
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (row_base_sq F p g) (sq_nonneg (sieveW F p))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((row_weight_sq F p).trans
      (by linarith [sieve_w_pos F p])) (sq_nonneg _)
  rw [sum_inner]
  calc
    _ ≤ ∑ p, X p * Y p := by
      refine sum_le_sum fun p _ => ?_
      rw [row_smul_inner, row_base_cut F p g u _ (hφ p)]
      unfold X Y
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sieve_w_pos F p).le
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      apply le_trans (sum_mul_sq_le_sq_mul_sq univ X Y)
      apply le_trans (mul_le_mul_of_nonneg_right hx (sum_nonneg fun _ _ => sq_nonneg _))
      change _ ≤ (‖g‖ * (2 * Real.sqrt (sieveB F) * Real.sqrt (∑ p, Y p^2)))^2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      exact le_of_eq (by ring)

lemma used_cut (g : SieveSpace F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x, g x ≠ 0 → usedMass F x ≤ A) :
    ‖rowCut F (usedMass F) g‖ ≤ A * ‖g‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq g, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hu : 0 ≤ usedMass F x := sum_nonneg fun p _ => (sieve_w_pos F p).le
  rw [rowCut_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, mul_pow]
  by_cases hx : g x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu (h x hx) _) (sq_nonneg _)

lemma row_recur (f u : SieveSpace F) (φ : P → SieveRow F → ℝ) (j : ℕ)
    (hφ : ∀ p x, rowExpansion F f j (update x p 0) ≠ 0 → φ p x = 1)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ x, rowExpansion F f j x ≠ 0 → usedMass F x ≤ A) :
    sieveB F * ⟪rowExpansion F f j,u⟫_ℝ ≤ (j+1:ℝ) * ⟪rowExpansion F f (j+1),u⟫_ℝ +
      ‖rowExpansion F f j‖ * (A * ‖u‖ + 2 * Real.sqrt (sieveB F) *
        Real.sqrt (∑ p, ‖rowCut F (φ p) (rowMean F p u)‖^2)) := by
  rw [← row_smul_inner, row_defect F f j, inner_add_left, inner_add_left,
    row_smul_inner, add_assoc, mul_add ‖rowExpansion F f j‖]
  apply add_le_add le_rfl
  apply add_le_add _ (row_penalty F u _ φ hφ)
  apply le_trans (real_inner_le_norm _ _)
  rw [mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (used_cut F _ hA ha) (norm_nonneg _)

def rowNear (Ω : SieveRow F → Prop) : ℕ → SieveRow F → Prop
  | 0, x => Ω x
  | j+1, x => ∃ p, rowNear Ω j (update x p 0)

omit [∀ p, Nontrivial (F p)] in
lemma row_activated (Ω : SieveRow F → Prop) (f : SieveSpace F)
    (hf : ∀ x, f x ≠ 0 → Ω x) (j : ℕ) (x : SieveRow F)
    (hx : rowExpansion F f j x ≠ 0) : rowNear F Ω j x := by
  induction j generalizing x with
  | zero => exact hf x hx
  | succ j ih =>
    rw [rowNear]
    by_contra! hc
    apply hx
    rw [row_step, sum_eq_zero, smul_zero]
    intro p _
    have hz : rowExpansion F f j (update x p 0) = 0 := by
      by_contra hne
      exact hc p (ih _ hne)
    rw [hz, mul_zero]

omit [∀ p, Nontrivial (F p)] in
lemma row_active_cost {W : ℝ} (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    {H k : ℕ} (f : SieveSpace F)
    (hf : ∀ x, f x ≠ 0 → (rowActive F x).card ≤ H)
    (j : ℕ) (hj : j ≤ k) (x : SieveRow F) (hx : rowExpansion F f j x ≠ 0) :
    usedMass F x ≤ (H+k:ℝ) * W := by
  unfold usedMass
  apply le_trans (sum_le_sum fun p _ => hW p)
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hw
  exact_mod_cast (row_height F f hf j x hx).trans (Nat.add_le_add_left hj H)

theorem row_coercive (f u : SieveSpace F) (φ : P → SieveRow F → ℝ)
    (Ω : SieveRow F → Prop) {H k : ℕ} {ε W : ℝ}
    (hB : 0 < sieveB F) (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    (hΩ : ∀ x, f x ≠ 0 → Ω x) (hf : ∀ x, f x ≠ 0 → (rowActive F x).card ≤ H)
    (hx : ⟪f,u⟫_ℝ = ‖f‖^2)
    (hφ : ∀ j < k, ∀ p x, rowNear F Ω j (update x p 0) → φ p x = 1)
    (hs : Fock.Saving (sieveAmplitude F) (-Real.sqrt (sieveB F)) k ε (encode (rowPack F) f))
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (sieveB F + 1)^k * ε ≤ 1)
    (hsize : 2 * sieveB F ≤ k+1)
    (hrare : 6 * (k+1:ℝ) * ((H+k:ℝ) * W) * Real.exp (sieveB F) ≤ 1) :
    ‖u‖^2 / 2 ≤ ‖u‖^2 +
      10 * (k+1:ℝ)^2 * Real.exp (2*sieveB F) * (1+sieveB F) *
        (∑ p, ‖rowCut F (φ p) (rowMean F p u)‖^2) -
      Real.exp (sieveB F) / 64 * ‖f‖^2 := by
  have hh := random_sieve_coercive (g := rowExpansion F f) (u := u) hB.le hsize
    (row_norm F f hB hs hk he he' hsmall) hx (by positivity : 0 ≤ (H+k:ℝ)*W)
    (Real.sqrt_nonneg _) hrare
    (fun j hj => row_recur F f u φ j
      (fun p x h => hφ j hj p x (row_activated F Ω f hΩ j _ h)) (by positivity)
      (row_active_cost F hw hW f hf j hj.le))
  rwa [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), row_start] at hh

end
end Seven
end

-- RowFrequency
section
open scoped Classical InnerProductSpace
open Finset Function
namespace Seven
noncomputable section

lemma particles_sum_group {β G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : β → G) (w : Fin n → β) :
    ((particles w).map f).sum = ∑ i, f (w i) := by
  induction n with
  | zero => simp [particles]
  | succ n ih =>
    rw [particles_erase w 0, Multiset.map_add, Multiset.sum_add, ih, Fin.sum_univ_succ]
    simp [Fin.removeNth]

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, Γ →+ F p) [Fintype P]

def rowShift (x : SieveRow F) : AddChar Γ ℂ :=
  ∑ p, (x p).compAddMonoidHom (π p)

lemma rowShift_zero : rowShift F π 0 = 0 := by
  unfold rowShift
  apply sum_eq_zero
  intro i _
  ext
  rfl

lemma rowShift_change (x : SieveRow F) (p : P) (v : AddChar (F p) ℂ) :
    rowShift F π (update x p v) = rowShift F π (update x p 0) + v.compAddMonoidHom (π p) := by
  unfold rowShift
  rw [← sum_erase_add _ _ (mem_univ p), ← sum_erase_add _ _ (mem_univ p), update_self,
    update_self, show (0 : AddChar (F p) ℂ).compAddMonoidHom (π p) = 0 by ext; rfl, add_zero]
  congr 1
  exact sum_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1,
    update_of_ne (mem_erase.mp hi).1]

variable [∀ p, Fintype (F p)]

lemma rowShift_pack (x : SieveRow F) :
    rowShift F π x = ∑ v ∈ rowPack F x, sieveLift F π v := by
  let g (p : P) := (x p).compAddMonoidHom (π p)
  calc
    _ = ∑ p ∈ rowActive F x, g p := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro p _ hp
      have hx : x p = 0 := by simpa [mem_active] using hp
      unfold g
      rw [hx]
      ext
      rfl
    _ = _ := by
      rw [← row_pack_sum]
      exact sum_congr rfl fun v hv => by unfold g; rw [(mem_pack F x v).mp hv]; rfl

lemma rowShift_eq {n : ℕ} {w : Fin n → SieveLabel F} {x : SieveRow F}
    (hw : particles w = (rowPack F x).val) (κ : AddChar Γ ℂ) :
    maskFrequency (sieveLift F π) κ w = κ + rowShift F π x := by
  rw [maskFrequency, rowShift_pack, ← particles_sum_group, hw]
  rfl

def shiftBall : ℕ → Finset (AddChar Γ ℂ)
  | 0 => {0}
  | j+1 => (shiftBall j ×ˢ (univ : Finset (SieveLabel F))).image
      (fun z => z.1 + sieveLift F π z.2) ∪ shiftBall j

lemma shiftBall_le {i j : ℕ} (h : i ≤ j) : shiftBall F π i ⊆ shiftBall F π j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    rw [shiftBall]
    exact ih.trans subset_union_right

lemma shiftBall_add {j : ℕ} {d : AddChar Γ ℂ} (hd : d ∈ shiftBall F π j)
    (p : P) (v : AddChar (F p) ℂ) :
    d + v.compAddMonoidHom (π p) ∈ shiftBall F π (j+1) := by
  rw [shiftBall]
  by_cases hv : v = 0
  · rw [hv, show (0 : AddChar (F p) ℂ).compAddMonoidHom (π p) = 0 by ext; rfl, add_zero]
    exact mem_union_right _ hd
  exact mem_union_left _ (mem_image.mpr ⟨(d, ⟨p,v,hv⟩),
    mem_product.mpr ⟨hd,mem_univ _⟩,rfl⟩)

lemma shiftBall_size (j : ℕ) :
    (shiftBall F π j).card ≤ (Fintype.card (SieveLabel F) + 1)^j := by
  induction j with
  | zero => simp [shiftBall]
  | succ j ih =>
    rw [shiftBall, pow_succ]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_right card_image_le _).trans
    rw [card_product, card_univ, mul_add, mul_one]
    gcongr

lemma row_near_frequency (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ)
    {j : ℕ} {x : SieveRow F}
    (h : rowNear F (fun y => Ω (κ + rowShift F π y)) j x) :
    ∃ ξ, Ω ξ ∧ ∃ d ∈ shiftBall F π j, κ + rowShift F π x = ξ + d := by
  induction j generalizing x with
  | zero => exact ⟨_,h,0,by simp [shiftBall],(add_zero _).symm⟩
  | succ j ih =>
    rw [rowNear] at h
    obtain ⟨p,hp⟩ := h
    obtain ⟨ξ,hξ,d,hd,he⟩ := ih hp
    refine ⟨ξ,hξ,_,shiftBall_add F π hd p (x p),?_⟩
    have hh := rowShift_change F π x p (x p)
    rw [update_eq_self] at hh
    rw [hh, ← add_assoc, he, add_assoc]

def SectorEstimate (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ) (H k : ℕ) (ε : ℝ) :=
  ∀ n ≤ H, ∀ f : Sector (SieveLabel F) n,
    (∀ w, f w ≠ 0 → Ω (maskFrequency (sieveLift F π) κ w)) →
    ∀ j, 0 < j → j ≤ k → sieveB F ^ j * sectorEnergy (sieveAmplitude F) j f ≤ ε^2 * ‖f‖^2

lemma row_saving {Ω : AddChar Γ ℂ → Prop} {κ : AddChar Γ ℂ} {H k : ℕ} {ε : ℝ}
    (h : SectorEstimate F π Ω κ H k ε)
    (hB : 0 < sieveB F) (f : SieveSpace F)
    (hf : ∀ x, f x ≠ 0 → (rowActive F x).card ≤ H)
    (hΩ : ∀ x, f x ≠ 0 → Ω (κ + rowShift F π x)) :
    Fock.Saving (sieveAmplitude F) (-Real.sqrt (sieveB F)) k ε (encode (rowPack F) f) := by
  have hw (n : ℕ) (w : Fin n → SieveLabel F) (hn : encode (rowPack F) f n w ≠ 0) :
      n ≤ H ∧ Ω (maskFrequency (sieveLift F π) κ w) := by
    by_cases he : ∃ x, particles w = (rowPack F x).val
    · obtain ⟨x,hx⟩ := he
      rw [encode_apply (row_pack_hereditary F).inj f w hx] at hn
      have ht := particles_card w
      rw [hx] at ht
      change (rowPack F x).card = n at ht
      rw [row_pack_card] at ht
      rw [rowShift_eq F π hx]
      exact ⟨ht ▸ hf x hn, hΩ _ hn⟩
    push Not at he
    exact False.elim (hn (encode_none f w he))
  intro n j hj hk
  rw [neg_sq, Real.sq_sqrt hB.le]
  by_cases hn : n ≤ H
  · exact h n hn _ (fun w he => (hw n w he).2) j hj hk
  have hz : encode (rowPack F) f n = 0 := by
    apply PiLp.ext
    intro w
    exact by_contra fun h0 => hn (hw n w h0).1
  rw [hz, sectorEnergy, joint_zero, norm_zero]
  simp

def rowIndicator (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ) (u : SieveSpace F) :
    SieveSpace F :=
  WithLp.toLp 2 fun x => if Ω (κ + rowShift F π x) then u x else 0

omit [∀ p, Fintype (F p)] in
lemma rowIndicator_apply (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ) (u : SieveSpace F)
    (x : SieveRow F) :
    rowIndicator F π Ω κ u x = if Ω (κ + rowShift F π x) then u x else 0 := rfl

lemma rowIndicator_inner (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ) (u : SieveSpace F) :
    ⟪rowIndicator F π Ω κ u,u⟫_ℝ = ‖rowIndicator F π Ω κ u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  exact sum_congr rfl fun x _ => by rw [rowIndicator_apply]; split <;> simp

lemma rowIndicator_bound (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ) (u : SieveSpace F)
    (Ψ : AddChar Γ ℂ → ℝ) (hΨ : ∀ ξ, |Ψ ξ| ≤ 1) (hs : ∀ ξ, Ψ ξ ≠ 0 → Ω ξ) :
    ‖rowCut F (fun x => Ψ (κ + rowShift F π x)) u‖^2 ≤ ‖rowIndicator F π Ω κ u‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun x _ => ?_
  rw [rowCut_apply, norm_smul, Real.norm_eq_abs, rowIndicator_apply]
  split
  · apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_left (norm_nonneg _) (hΨ _)
  · next h =>
    have hz : Ψ (κ + rowShift F π x) = 0 := by_contra fun hn => h (hs _ hn)
    simp [hz]

def SieveWindow (Ω : AddChar Γ ℂ → Prop) (φ : P → AddChar Γ ℂ → ℝ) (k : ℕ) :=
  ∀ p ξ, Ω ξ → ∀ d ∈ shiftBall F π k, φ p (ξ+d) = 1

lemma row_window {Ω : AddChar Γ ℂ → Prop} {φ : P → AddChar Γ ℂ → ℝ} {k : ℕ}
    (h : SieveWindow F π Ω φ k)
    (κ : AddChar Γ ℂ) (j : ℕ) (hj : j < k) (p : P) (x : SieveRow F)
    (hx : rowNear F (fun y => Ω (κ + rowShift F π y)) j (update x p 0)) :
    φ p (κ + rowShift F π x) = 1 := by
  obtain ⟨ξ,hξ,d,hd,he⟩ := row_near_frequency F π Ω κ hx
  have hh := rowShift_change F π x p (x p)
  rw [update_eq_self] at hh
  rw [hh, ← add_assoc, he, add_assoc]
  exact h p ξ hξ _ (shiftBall_le F π hj (shiftBall_add F π hd p (x p)))

def sievePenalty (B : ℝ) (k : ℕ) := 10 * (k+1:ℝ)^2 * Real.exp (2*B) * (1+B)
def sieveSaving (B : ℝ) := Real.exp B / 64

variable [∀ p, Nontrivial (F p)]

set_option maxHeartbeats 600000 in
theorem sieve_form_lower (u : SieveSpace F) (κ : AddChar Γ ℂ)
    (Ω : AddChar Γ ℂ → Prop) (Ψ : AddChar Γ ℂ → ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    {H k : ℕ} {W ε : ℝ} (hB : 0 < sieveB F)
    (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    (hu : ∀ x, u x ≠ 0 → (rowActive F x).card ≤ H)
    (hΨ : ∀ ξ, |Ψ ξ| ≤ 1) (hs : ∀ ξ, Ψ ξ ≠ 0 → Ω ξ)
    (hφ : SieveWindow F π Ω φ k)
    (h : SectorEstimate F π Ω κ H k ε)
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (sieveB F + 1)^k * ε ≤ 1)
    (hsize : 2 * sieveB F ≤ k+1)
    (hrare : 6 * (k+1:ℝ) * ((H+k:ℝ) * W) * Real.exp (sieveB F) ≤ 1) :
    ‖u‖^2 / 2 ≤ ‖u‖^2 + sievePenalty (sieveB F) k *
      (∑ p, ‖rowCut F (fun x => φ p (κ + rowShift F π x)) (rowMean F p u)‖^2) -
      sieveSaving (sieveB F) * ‖rowCut F (fun x => Ψ (κ + rowShift F π x)) u‖^2 := by
  let f := rowIndicator F π Ω κ u
  have ha (x : SieveRow F) (hx : f x ≠ 0) : Ω (κ + rowShift F π x) := by
    by_contra hn
    exact hx (ite_eq_right hn)
  have hf (x : SieveRow F) (hx : f x ≠ 0) : (rowActive F x).card ≤ H :=
    hu x (by simpa only [f, rowIndicator_apply, ite_eq_left (ha x hx)] using hx)
  have hr := row_coercive F f u (fun p x => φ p (κ + rowShift F π x))
    (fun x => Ω (κ + rowShift F π x)) hB hw hW ha hf (rowIndicator_inner F π Ω κ u)
    (row_window F π hφ κ) (row_saving F π h hB f hf ha) hk he he' hsmall hsize hrare
  exact hr.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (rowIndicator_bound F π Ω κ u Ψ hΨ hs) (by unfold sieveSaving; positivity :
      0 ≤ sieveSaving (sieveB F))) _)

end
end Seven
end

