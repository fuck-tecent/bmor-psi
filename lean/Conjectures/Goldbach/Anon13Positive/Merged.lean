import Conjectures.Goldbach.Anon13Eventual.ApBase
import Conjectures.Goldbach.Anon13Zeros.Simulation
import Conjectures.Erdos.SkolemInputCertificate

namespace APos
open AP Finset
-- Adapted from AP ApMerge with the smaller lcm period and an offset past the initial block.
private theorem merge_support {k : ℕ} (hk : 0 < k) (r : ℕ) (A Z : Fin k → ℂ) :
    ∃ (S : Finset ℂ) (c : ℂ → ℂ), S.card ≤ k ∧
      (∀ z ∈ S, c z ≠ 0 ∧ z ≠ 0 ∧ ∃ j, z = Z j ^ CobaltSkolem.period k) ∧
      ∀ n : ℕ, powerSum A Z (k + r + CobaltSkolem.period k * n) = ∑ z ∈ S, c z * z ^ n := by
  classical
  let f := fun j => Z j ^ CobaltSkolem.period k
  let g := fun j => A j * Z j ^ (k + r)
  let c := fun z => ∑ j with f j = z, g j
  let S := (univ.image f).filter (fun z => c z ≠ 0)
  refine ⟨S, c, (card_filter_le _ _).trans (card_image_le.trans ?_), ?_, ?_⟩
  · simp
  · intro z hz
    obtain ⟨hz', hc⟩ := mem_filter.mp hz
    obtain ⟨j, _, hj⟩ := mem_image.mp hz'
    refine ⟨hc, ?_, j, hj.symm⟩
    intro h
    apply hc
    refine sum_eq_zero fun i hi => ?_
    have hf : Z i ^ CobaltSkolem.period k = 0 := (mem_filter.mp hi).2.trans h
    have hz0 : Z i = 0 := by
      by_contra hi'
      exact pow_ne_zero _ hi' hf
    simp [g, hz0, pow_add, hk.ne']
  · intro n
    calc
      powerSum A Z (k + r + CobaltSkolem.period k * n) =
          ∑ z ∈ univ.image f, c z * z ^ n := by
        unfold powerSum
        symm
        apply sum_image'
        intro i _
        dsimp only [c]
        rw [sum_mul]
        refine sum_congr rfl fun j hj => ?_
        rw [← (mem_filter.mp hj).2]
        simp only [g, f, pow_add, pow_mul, mul_assoc]
      _ = ∑ z ∈ S, c z * z ^ n := by
        symm
        refine sum_subset (filter_subset _ _) fun z hz h => ?_
        have hc : c z = 0 := by
          by_contra h'
          exact h (mem_filter.mpr ⟨hz, h'⟩)
        rw [hc, zero_mul]

theorem merged {c v : List ℤ} {u : ℕ → ℤ} (hk : 0 < c.length)
    (hu : Rec c v u) (hs : Squarefree (charP c)) (r : ℕ) :
    let L := CobaltSkolem.period c.length
    (∀ n, u (c.length + r + L * n) = 0) ∨
    ∃ m ≤ c.length, ∃ hm : 0 < m, ∃ a z : Fin m → ℂ,
      (∀ i, a i ≠ 0) ∧ Sep z ∧
      (∀ i, ∃ x : ℂ, Polynomial.aeval x (charP c) = 0 ∧ z i = x ^ L) ∧
      (∀ i, ‖z i‖ ≤ ‖z ⟨0,hm⟩‖) ∧
      ∀ n, (u (c.length + r + L * n) : ℂ) = powerSum a z n := by
  classical
  intro L
  obtain ⟨A,Z,hbase⟩ := base_exists c v hk hs
  obtain ⟨S,f,hcard,hnz,hexp⟩ := merge_support hk r A Z
  by_cases h : S.Nonempty
  · right
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image (fun z => ‖z‖) h
    have hm : 0 < S.card := card_pos.mpr h
    let i₀ : Fin S.card := ⟨0,hm⟩
    let p : S := ⟨x,hx⟩
    let e := (Equiv.swap i₀ (S.equivFin p)).trans S.equivFin.symm
    let z := fun i => (e i).val
    have he : z i₀ = x := by simp [z,e,p]
    have hroot (i) : ∃ y : ℂ, Polynomial.aeval y (charP c) = 0 ∧ z i = y ^ L := by
      obtain ⟨j,hj⟩ := (hnz _ (e i).property).2.2
      exact ⟨Z j,hbase.1.2 j,hj⟩
    refine ⟨S.card,hcard,hm,f ∘ z,z,fun i => (hnz _ (e i).property).1,
      ⟨fun i => (hnz _ (e i).property).2.1,?_⟩,hroot,?_,?_⟩
    · intro i j hij q hq heq
      obtain ⟨a,ha,hia⟩ := hroot i
      obtain ⟨b,hb,hjb⟩ := hroot j
      have hb0 : b ≠ 0 := by
        intro hb'
        exact (hnz _ (e j).property).2.1 (show z j = 0 by
          rw [hjb,hb',zero_pow (show L ≠ 0 from (Anon13Zeros.period_pos c.length).ne')])
      have hne : charP c ≠ 0 := Polynomial.ne_zero_of_natDegree_gt
        (hk.trans_eq (char_degree c).symm)
      rw [hia,hjb] at heq
      apply hij
      apply e.injective
      apply Subtype.ext
      change z i = z j
      rw [hia,hjb]
      exact CobaltSkolem.separate (char_degree c)
        (Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hne,ha⟩))
        (Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hne,hb⟩)) hb0 hq heq
    · intro i
      change ‖z i‖ ≤ ‖z i₀‖
      rw [he]
      exact hmax _ (e i).property
    · intro n
      rw [← base_eq hbase hu,hexp]
      exact (sum_coe_sort S (fun y => f y * y ^ n)).symm.trans
        (Equiv.sum_comp e (fun y : S => f y * (y : ℂ) ^ n)).symm
  · left
    intro n
    have he := (base_eq hbase hu (c.length + r + L*n)).symm.trans (hexp n)
    simpa [Finset.not_nonempty_iff_eq_empty.mp h] using he
end APos
