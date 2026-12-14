import Conjectures.Tfc.Route256Part02.Continuity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

private lemma abstract_split (K0 : Set (Fin 5 → ℝ)) (A : (Fin 5 → ℝ) → ℝ)
    (hK0_comp : IsCompact K0) (hA_cont : Continuous A) :
    ∀ ref : Fin 5 → ℝ, ref ∈ K0 →
      (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K0, dist z ref < δ → z = ref) →
      IsCompact (K0 \ {ref}) ∧ (K0 \ {ref} = ∅ → {c | c ∈ K0 ∧ A c = sInf (A '' K0)} = {ref}) ∧
      ((K0 \ {ref}).Nonempty →
        (∃ z ∈ K0 \ {ref}, A z = sInf (A '' (K0 \ {ref}))) ∧
        (A ref < sInf (A '' (K0 \ {ref})) → {c | c ∈ K0 ∧ A c = sInf (A '' K0)} = {ref}) ∧
        (A ref = sInf (A '' (K0 \ {ref})) → ref ∈ {c | c ∈ K0 ∧ A c = sInf (A '' K0)} ∧
          ∃ z ∈ {c | c ∈ K0 ∧ A c = sInf (A '' K0)}, z ≠ ref) ∧
        (sInf (A '' (K0 \ {ref})) < A ref → ref ∉ {c | c ∈ K0 ∧ A c = sInf (A '' K0)} ∧
          {c | c ∈ K0 ∧ A c = sInf (A '' K0)}.Nonempty ∧
          {c | c ∈ K0 ∧ A c = sInf (A '' K0)} ⊆ K0 \ {ref})) := by
  intro ref href hiso
  set out : Set (Fin 5 → ℝ) := K0 \ {ref}
  set a0 : ℝ := sInf (A '' K0)
  set M : Set (Fin 5 → ℝ) := {c | c ∈ K0 ∧ A c = a0}
  have hout_comp : IsCompact out := by
    obtain ⟨δ, hδ_pos, hδ⟩ := hiso
    have hout_eq : out = K0 ∩ (Metric.ball ref δ)ᶜ := by
      ext z
      simp only [out, Set.mem_diff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff,
        Metric.mem_ball]
      constructor
      · rintro ⟨hz, hne⟩
        refine ⟨hz, fun hlt => hne (hδ z hz hlt)⟩
      · rintro ⟨hz, hge⟩
        refine ⟨hz, fun heq => hge (by rw [heq, dist_self]; exact hδ_pos)⟩
    rw [hout_eq]
    exact hK0_comp.inter_right Metric.isOpen_ball.isClosed_compl
  refine ⟨hout_comp, ?_, ?_⟩
  · intro hout_empty
    have hK0_eq : K0 = {ref} := by
      ext z
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hz
        by_contra hne
        have : z ∈ out := ⟨hz, hne⟩
        rw [hout_empty] at this
        exact this
      · rintro rfl; exact href
    have ha0_eq : a0 = A ref := by
      dsimp only [a0]
      rw [hK0_eq, Set.image_singleton, csInf_singleton]
    ext z
    simp only [M, Set.mem_setOf_eq, Set.mem_singleton_iff, hK0_eq, ha0_eq]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl; exact ⟨rfl, rfl⟩
  · intro hout_ne
    set m : ℝ := sInf (A '' out)
    obtain ⟨z0, hz0_out, hz0_min⟩ := hout_comp.exists_isMinOn hout_ne hA_cont.continuousOn
    have hbdd_out : BddBelow (A '' out) := by
      refine ⟨A z0, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      exact hz0_min hw
    have hm_eq : A z0 = m := by
      apply le_antisymm
      · refine le_csInf (hout_ne.image A) ?_
        rintro y ⟨w, hw, rfl⟩
        exact hz0_min hw
      · exact csInf_le hbdd_out ⟨z0, hz0_out, rfl⟩
    have hK0_ins : K0 = insert ref out := by
      ext z
      simp only [out, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · intro hz
        by_cases h : z = ref
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩
      · rintro (rfl | ⟨hz, _⟩)
        · exact href
        · exact hz
    have ha0_min : a0 = min (A ref) m := by
      dsimp only [a0, m]
      rw [hK0_ins, Set.image_insert_eq, csInf_insert hbdd_out (hout_ne.image A)]
    refine ⟨⟨z0, hz0_out, hm_eq⟩, ?_, ?_, ?_⟩
    · intro hlt
      have ha0_ref : a0 = A ref := by rw [ha0_min, min_eq_left hlt.le]
      ext z
      simp only [M, Set.mem_setOf_eq, Set.mem_singleton_iff, ha0_ref]
      constructor
      · rintro ⟨hzK, hzA⟩
        by_contra hne
        have hz_out : z ∈ out := ⟨hzK, hne⟩
        have hm_le : m ≤ A z := csInf_le hbdd_out ⟨z, hz_out, rfl⟩
        linarith
      · rintro rfl; exact ⟨href, rfl⟩
    · intro heq
      have ha0_ref : a0 = A ref := by rw [ha0_min, heq, min_self]
      refine ⟨⟨href, ha0_ref.symm⟩, z0, ⟨hz0_out.1, ?_⟩, hz0_out.2⟩
      rw [hm_eq, ha0_ref, heq]
    · intro hlt
      have ha0_m : a0 = m := by rw [ha0_min, min_eq_right hlt.le]
      refine ⟨?_, ⟨z0, hz0_out.1, by rw [hm_eq, ha0_m]⟩, ?_⟩
      · rintro ⟨_, hA⟩
        linarith
      · intro z ⟨hzK, hzA⟩
        refine ⟨hzK, ?_⟩
        intro hzr
        rw [Set.mem_singleton_iff] at hzr
        rw [hzr] at hzA
        linarith

theorem Conjectures.Tfc.Route256Part02 : (by
    classical
    exact
    let N : ℕ := 3; let α : ℝ := 1; let p : ℝ := 3/2; let q : ℝ := 4;
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let I := Set.Icc (-1 : ℝ) 1;
    let Field := ContinuousMap I ℝ;
    let μ := ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
      (fun t => ENNReal.ofReal ((2/Real.pi)*Real.sqrt (1-(t.val)^2)));
    let v := fun t : I => (1+t.val)/2;
    let U := fun (l : ℕ) (t : I) => (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val;
    let cf := fun (W : I → ℝ) (l : ℕ) => ∫ t, W t*U l t ∂μ;
    let w := Function.invFun (fun s : ℝ => s+s^5);
    let src := fun (t : I) (s : ℝ) =>
      let z := v t*s;
      let b := if v t = 1 then 3 else min 3 ((12/25)*v t/(1-v t));
      let c := max (-b) (min b z);
      let y := w c;
      if v t = 0 then 0 else 5/(v t)^2*(y^3+3*y^2/(1+5*y^4)*(z-c));
    let ns := fun (W : Field) t => src t (W t);
    let graph := fun (k : ℕ) (c : Fin k → ℝ) (W : Field) =>
      (∀ i : Fin k, cf W i = c i) ∧ (∀ j : ℕ, k ≤ j → ((j:ℝ)+1)*cf W j = cf (ns W) j);
    let field := fun (k : ℕ) (c : Fin k → ℝ) => Classical.epsilon (graph k c);
    let residual := fun (k : ℕ) (c : Fin k → ℝ) (i : Fin k) =>
      cf (ns (field k c)) i/((i:ℝ)+1)-c i;
    let vf := fun x : X => (1+‖x‖^2/100)⁻¹;
    let tp := fun x : X => (⟨max (-1) (min 1 (2*vf x-1)), by
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : I);
    let embed := fun (u : X → ℝ) (W : Field) =>
      ∀ᵐ x ∂MeasureTheory.volume, potential u x = vf x * W (tp x);
    let cap : ℝ := 277719101830822407068413473217364339758390514616179200088 / (2:ℝ)^192;
    let YY := fun (c : Fin 5 → ℝ) (t : I) =>
      Function.invFun (fun s : ℝ => s+(v t)^4*s^5) (field 5 c t);
    let A := fun c => 250*Real.pi^2*∫ t, v t*(YY c t)^4 ∂μ;
    let B := fun c => 250*Real.pi^2*∫ t, (v t)^5*(YY c t)^8 ∂μ;
    let legal := fun c : Fin 5 → ℝ =>
      c ≠ 0 ∧ residual 5 c = 0 ∧ (∀ t : I, 0 ≤ field 5 c t ∧ v t*field 5 c t ≤ 3 ∧
        (1-v t)*field 5 c t ≤ 12/25) ∧ B c = 2*A c/7;
    let K0 : Set (Fin 5 → ℝ) := {c | legal c ∧ A c ≤ 250*Real.pi^2*cap};
    let g := sInf (E '' {u : X → ℝ | admissible u});
    let a0 := sInf (A '' K0);
    let M : Set (Fin 5 → ℝ) := {c | c ∈ K0 ∧ A c = a0};

    ∀ ref : Fin 5 → ℝ, ref ∈ K0 →
      (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K0, dist z ref < δ → z = ref) →
      let out := K0 \ {ref};
      IsCompact out ∧ (out = ∅ → M = {ref}) ∧
      (out.Nonempty →
        let m := sInf (A '' out);
        (∃ z ∈ out, A z = m) ∧
        (A ref < m → M = {ref}) ∧
        (A ref = m → ref ∈ M ∧ ∃ z ∈ M, z ≠ ref) ∧
        (m < A ref → ref ∉ M ∧ M.Nonempty ∧ M ⊆ out))) := by
  classical
  dsimp only
  exact abstract_split Route256Part02Helpers.K0Set Route256Part02Helpers.AFun
    Route256Part02Helpers.isCompact_K0 Route256Part02Helpers.continuous_A
