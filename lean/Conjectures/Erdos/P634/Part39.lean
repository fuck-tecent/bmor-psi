import Conjectures.Erdos.P634.Part01
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part30
import Conjectures.Erdos.P634.Part35
import Conjectures.Erdos.P634.Part36
import Conjectures.Erdos.P634.Part38

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_39_01
namespace Erdos634.Draft.HalfTurnR3R4Glue

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4

def Present {N : ℕ} (D : CongruentDissection N) (S : Set Plane) : Prop :=
  ∃ i, Set.range (D.tile i).pts = S

structure ModelDataE {N : ℕ} (D : CongruentDissection N) (e f α β γ : ℝ) : Prop where
  hs0 : sideOpp D.model 0 = e * f
  hs1 : sideOpp D.model 1 = f ^ 2 - e ^ 2
  hs2 : sideOpp D.model 2 = f ^ 2
  hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α
  hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β
  hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ

def EdgeIs {N : ℕ} (D : CongruentDissection N) (ε : Fin N × Fin 3) (p q : Plane) : Prop :=
  ({(D.tile ε.1).pts ε.2, (D.tile ε.1).pts (ε.2 + 1)} : Set Plane) = {p, q}

def IsMirror (V X Y M : Plane) : Prop := M ≠ V ∧ dist M X = dist V X ∧ dist M Y = dist V Y

structure HFrame {N : ℕ} (D : CongruentDissection N) (e f : ℕ) (α β γ : ℝ) where
  A : Plane
  V : Plane
  P : Plane
  R : Plane
  uL : Plane
  uR : Plane
  h : Plane →ₗ[ℝ] ℝ
  
  hco : Nat.Coprime e f
  he : 2 ≤ e
  hef : e + 2 ≤ f
  hM : ModelDataE D e f α β γ
  hAng : MarchSlots.AngleData α β γ
  
  htarget : Set.range D.target.pts = {A, A + ((f : ℝ) ^ 3) • uL, R}
  hlegR : dist A R = (f : ℝ) ^ 3
  
  huL : ‖uL‖ = 1
  huR : ‖uR‖ = 1
  hV : V = A + ((f : ℝ) ^ 2) • uR
  hAP : dist A P = (f : ℝ) ^ 2 - (e : ℝ) ^ 2
  hVP : dist V P = (e : ℝ) * f
  hPJ1 : dist P (A + ((f : ℝ) ^ 2) • uL) = (e : ℝ) * f
  hh0 : h ≠ 0
  hhuR : h uR = 0
  hhP : h P < h A
  hhR : h A < h R
  
  hrbase : ∀ t : ℝ, 0 < t →
    A + ((f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + t) • uR ∉ D.target.carrier
  hrint : ∀ t : ℝ, 0 < t → t < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) →
    A + t • uR ∈ interior D.target.carrier
  hPint : P ∈ interior D.target.carrier
  
  hT1 : Present D {A, A + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • uR, A + (1 / (f : ℝ)) • (R - A)}
  hT2 : Present D {A, V, P}
  hT3 : Present D {A, P, A + ((f : ℝ) ^ 2) • uL}

theorem localAngle_of_oppSideE {N : ℕ} (D : CongruentDissection N) {a b c α β γ : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs0 : sideOpp D.model 0 = a) (hs1 : sideOpp D.model 1 = b) (hs2 : sideOpp D.model 2 = c)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (i : Fin N) (j : Fin 3) :
    (dist ((D.tile i).pts (j + 1)) ((D.tile i).pts (j + 2)) = a →
      (D.tile i).localAngle ((D.tile i).pts j) = α) ∧
    (dist ((D.tile i).pts (j + 1)) ((D.tile i).pts (j + 2)) = b →
      (D.tile i).localAngle ((D.tile i).pts j) = β) ∧
    (dist ((D.tile i).pts (j + 1)) ((D.tile i).pts (j + 2)) = c →
      (D.tile i).localAngle ((D.tile i).pts j) = γ) := by
  rw [Tri.localAngle_vertex]
  obtain ⟨k, hk, hd⟩ :=
    Erdos634.CornerBaseEdgesReal.congruent_opposite_side (D.tiles_congruent i).symm j
  rw [hk]
  simp only [sideOpp] at hs0 hs1 hs2
  fin_cases k <;> simp at hd hs0 hs1 hs2 ⊢
  · refine ⟨fun _ => hα', fun h => ?_, fun h => ?_⟩
    · exact absurd (hs0.symm.trans (hd.trans h)) hab
    · exact absurd (hs0.symm.trans (hd.trans h)) hac
  · refine ⟨fun h => ?_, fun _ => hβ', fun h => ?_⟩
    · exact absurd (hs1.symm.trans (hd.trans h)) hab.symm
    · exact absurd (hs1.symm.trans (hd.trans h)) hbc
  · refine ⟨fun h => ?_, fun h => ?_, fun _ => hγ'⟩
    · exact absurd (hs2.symm.trans (hd.trans h)) hac.symm
    · exact absurd (hs2.symm.trans (hd.trans h)) hbc.symm

theorem localAngle_of_rangeE {N : ℕ} (D : CongruentDissection N) {a b c α β γ : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs0 : sideOpp D.model 0 = a) (hs1 : sideOpp D.model 1 = b) (hs2 : sideOpp D.model 2 = c)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {i : Fin N} {P Q R : Plane} (hr : Set.range (D.tile i).pts = {P, Q, R}) :
    (dist Q R = a → (D.tile i).localAngle P = α) ∧
    (dist Q R = b → (D.tile i).localAngle P = β) ∧
    (dist Q R = c → (D.tile i).localAngle P = γ) := by
  obtain ⟨k, hk⟩ := Erdos634.MarchInduction.mem_range_of_eq hr (Set.mem_insert P _)
  rw [← hk]
  have h := localAngle_of_oppSideE D hab hac hbc hs0 hs1 hs2 hα' hβ' hγ' i k
  have hd : dist ((D.tile i).pts (k + 1)) ((D.tile i).pts (k + 2)) = dist Q R := by
    rcases Erdos634.MarchInduction.vertex_data_of_range hr hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  rw [hd] at h
  exact h

theorem sides_distinct {e f : ℕ} (hco : Nat.Coprime e f) (he : 2 ≤ e) (hef : e < f) :
    ((e : ℝ) * f ≠ (f : ℝ) ^ 2 - (e : ℝ) ^ 2) ∧ ((e : ℝ) * f ≠ (f : ℝ) ^ 2) ∧
      ((f : ℝ) ^ 2 - (e : ℝ) ^ 2 ≠ (f : ℝ) ^ 2) := by
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) < f := by exact_mod_cast hef
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hN : e * f + e ^ 2 = f ^ 2 := by
      have : ((e * f + e ^ 2 : ℕ) : ℝ) = ((f ^ 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hdvd : e ∣ f ^ 2 := ⟨f + e, by rw [← hN]; ring⟩
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hco) hdvd
    omega
  · have hf : (0 : ℝ) < f := by linarith
    have : (e : ℝ) = f := by
      have h' : (e : ℝ) * f = f * f := by rw [h]; ring
      exact mul_right_cancel₀ hf.ne' h'
    linarith
  · have : (e : ℝ) ^ 2 = 0 := by linarith
    have : (e : ℝ) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith

theorem dist_self_add_unit {A u : Plane} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist A (A + s • u) = s := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
    Real.norm_of_nonneg hs]

theorem edge_len_mem {N : ℕ} (D : CongruentDissection N) {a b c : ℝ}
    (hs0 : sideOpp D.model 0 = a) (hs1 : sideOpp D.model 1 = b) (hs2 : sideOpp D.model 2 = c)
    (i : Fin N) (k : Fin 3) :
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = a ∨
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = b ∨
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = c := by
  obtain ⟨j, -, hd⟩ :=
    Erdos634.CornerBaseEdgesReal.congruent_opposite_side (D.tiles_congruent i).symm (k + 2)
  have h1 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have h2 : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
  rw [h1, h2] at hd
  have hd' : sideOpp D.model j = dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) := hd
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · left; rw [← hd', hs0]
  · right; left; rw [← hd', hs1]
  · right; right; rw [← hd', hs2]

theorem edgeIs_data {N : ℕ} {D : CongruentDissection N} {ε : Fin N × Fin 3} {p q : Plane}
    (h : EdgeIs D ε p q) :
    (D.tile ε.1).edge ε.2 = segment ℝ p q ∧
    openSegment ℝ ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) = openSegment ℝ p q ∧
    dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) = dist p q := by
  unfold EdgeIs at h
  rw [Set.pair_eq_pair_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [Tri.edge, h1, h2], by rw [h1, h2], by rw [h1, h2]⟩
  · exact ⟨by rw [Tri.edge, h1, h2, segment_symm], by rw [h1, h2, openSegment_symm],
      by rw [h1, h2, dist_comm]⟩

namespace HFrame

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}

noncomputable def rpt (F : HFrame D e f α β γ) (t : ℝ) : Plane := F.A + t • F.uR

noncomputable def near (F : HFrame D e f α β γ) : Finset (Fin N × Fin 3) :=
  D.toDissection.lineChain F.h (F.h F.A)

noncomputable def far (F : HFrame D e f α β γ) : Finset (Fin N × Fin 3) :=
  D.toDissection.lineChain (-F.h) (-(F.h F.A))

noncomputable def band (F : HFrame D e f α β γ) : Finset (Fin N × Fin 3) :=
  D.toDissection.lineChain F.h (F.h F.P)

def K (F : HFrame D e f α β γ) : Set Plane := {F.V, F.P, F.V + F.P - F.A}

def T2P (F : HFrame D e f α β γ) : Set Plane := {F.P, F.V + F.P - F.A, F.P + F.P - F.A}

def L (F : HFrame D e f α β γ) : Set Plane := {F.V, F.V + F.V - F.A, F.V + F.P - F.A}

def KV (F : HFrame D e f α β γ) : Set Plane :=
  {F.V + F.V - F.A, F.V + F.P - F.A, F.V + F.V + F.P - F.A - F.A}

theorem ray_whole_edge_runs (F : HFrame D e f α β γ) (n : ℕ) (hn : n = nStar f (f ^ 2 - e ^ 2))
    (hpure : ∀ k < n, ∃ ε ∈ F.near,
      EdgeIs D ε (F.rpt ((k : ℝ) * (f : ℝ) ^ 2)) (F.rpt (((k : ℝ) + 1) * (f : ℝ) ^ 2))) :
    ∃ x0 j ta tb tc na nb nc : ℕ, j ≤ n ∧ (j < n → ta = 0 ∧ tb = 0 ∧ tc = 0) ∧
      j * f ^ 2 + (ta * (e * f) + tb * (f ^ 2 - e ^ 2) + tc * f ^ 2) = x0 ∧
      na * (e * f) + nb * (f ^ 2 - e ^ 2) + nc * f ^ 2 = x0 ∧ 1 ≤ nb ∧
      x0 ≤ f * (f ^ 2 - e ^ 2) := by
  classical
  have hef := F.hef
  have he := F.he
  have hu1 : ‖F.uR‖ = 1 := F.huR
  have hu0 : F.uR ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hgd₁ : ∀ y, F.h y = F.h F.A ↔ F.h y = F.h F.A := fun _ => Iff.rfl
  have hgd₂ : ∀ y, (-F.h) y = -(F.h F.A) ↔ F.h y = F.h F.A := TraceCovering.neg_iff
  have hfR : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have heR : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hefR : (e : ℝ) < f := by exact_mod_cast (show e < f by omega)
  have hb_pos : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hc_pos : (0 : ℝ) < (f : ℝ) ^ 2 := by positivity
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  have hbL : (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ≤ (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by nlinarith
  have hA0 : F.A + (0 : ℝ) • F.uR = F.A := by rw [zero_smul, add_zero]
  have hrpt : ∀ t : ℝ, F.rpt t = F.A + t • F.uR := fun t => rfl
  
  have hint : ∀ x ∈ Set.Ioo 0 ((f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)),
      F.A + x • F.uR ∈ interior D.target.carrier := fun x hx => F.hrint x hx.1 hx.2
  
  have hback : ∀ t : ℝ, t < 0 → F.A + t • F.uR ∉ D.target.carrier := by
    intro t ht
    obtain ⟨kA, hkA⟩ := MarchInduction.mem_range_of_eq F.htarget (Set.mem_insert _ _)
    set s0 : ℝ := (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / 2 with hs0
    have hs0pos : 0 < s0 := by positivity
    have hv : s0 • F.uR ≠ 0 := smul_ne_zero hs0pos.ne' hu0
    have hin : D.target.pts kA + s0 • F.uR ∈ D.target.carrier := by
      rw [hkA]; exact interior_subset (hint s0 ⟨hs0pos, by rw [hs0]; linarith [mul_pos hfR hb_pos]⟩)
    have := TraceCovering.vertex_ray_out D.target kA hv hin
      (t := t / s0) (div_neg_of_neg_of_pos ht hs0pos)
    rwa [hkA, smul_smul, div_mul_cancel₀ _ hs0pos.ne'] at this
  have hstart : ¬ TraceCovering.Straddled D.toDissection F.h (F.h F.A) F.A ∧
      ¬ TraceCovering.Straddled D.toDissection (-F.h) (-(F.h F.A)) F.A := by
    have h1 := TraceCovering.not_straddled_of_outside_before (D := D.toDissection) (g := F.h)
      (d := F.h F.A) hgd₁ F.hh0 rfl F.hhuR hu0 (x₀ := 0) hback
    have h2 := TraceCovering.not_straddled_of_outside_before (D := D.toDissection) (g := -F.h)
      (d := -(F.h F.A)) hgd₂ F.hh0 rfl F.hhuR hu0 (x₀ := 0) hback
    rw [hA0] at h1 h2
    exact ⟨h1, h2⟩
  
  have hfwd : ∀ t : ℝ, (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < t → F.A + t • F.uR ∉ D.target.carrier := by
    intro t ht
    have := F.hrbase (t - (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) (by linarith)
    rwa [show (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + (t - (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
      = t by ring] at this
  have hend := And.intro
    (TraceCovering.not_straddled_of_outside_after (D := D.toDissection) (g := F.h)
      (d := F.h F.A) hgd₁ F.hh0 rfl F.hhuR hu0 hfwd)
    (TraceCovering.not_straddled_of_outside_after (D := D.toDissection) (g := -F.h)
      (d := -(F.h F.A)) hgd₂ F.hh0 rfl F.hhuR hu0 hfwd)
  
  obtain ⟨i1, hi1⟩ := F.hT1
  set Bp := F.A + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • F.uR with hBp
  set Rf := F.A + (1 / (f : ℝ)) • (F.R - F.A) with hRf
  obtain ⟨kA1, hkA1⟩ := MarchInduction.mem_range_of_eq hi1 (Set.mem_insert _ _)
  have hfin1 : kA1 + 2 + 1 = kA1 := by fin_cases kA1 <;> rfl
  have hfin2 : kA1 + 2 + 2 = kA1 + 1 := by fin_cases kA1 <;> rfl
  obtain ⟨m, hm01, hm2⟩ : ∃ m : Fin 3,
      (((D.tile i1).pts m = F.A ∧ (D.tile i1).pts (m + 1) = Bp) ∨
        ((D.tile i1).pts m = Bp ∧ (D.tile i1).pts (m + 1) = F.A)) ∧
      (D.tile i1).pts (m + 2) = Rf := by
    rcases MarchInduction.vertex_data_of_range hi1 hkA1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨kA1, Or.inl ⟨hkA1, h1⟩, h2⟩
    · exact ⟨kA1 + 2, Or.inr ⟨h2, by rw [hfin1, hkA1]⟩, by rw [hfin2, h1]⟩
  have hhB : F.h Bp = F.h F.A := TraceCovering.f_param rfl F.hhuR _
  have hhRf : F.h F.A < F.h Rf := by
    rw [hRf, map_add, map_smul, map_sub, smul_eq_mul]
    have := F.hhR
    have : 0 < 1 / (f : ℝ) * (F.h F.R - F.h F.A) := mul_pos (by positivity) (by linarith)
    linarith
  have he1 : (i1, m) ∈ F.far := by
    show (i1, m) ∈ D.toDissection.lineChain (-F.h) (-(F.h F.A))
    rw [Dissection.mem_lineChain]
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    refine ⟨?_, ?_, fun i => ?_⟩
    · rcases hm01 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hhB]
    · rcases hm01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hhB]
    · rcases h3 i m with rfl | rfl | rfl
      · rcases hm01 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hhB]
      · rcases hm01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hhB]
      · rw [hm2]; simp only [LinearMap.neg_apply, neg_le_neg_iff]; exact hhRf.le
  have hedge1 : (D.tile i1).edge m = segment ℝ F.A Bp := by
    rw [Tri.edge]
    rcases hm01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact segment_symm ℝ _ _
  have hdist1 : dist ((D.tile i1).pts m) ((D.tile i1).pts (m + 1)) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    have hdb : dist F.A Bp = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rw [hBp, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
        Real.norm_of_nonneg hb_pos.le]
    rcases hm01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hdb
    · rw [dist_comm]; exact hdb
  
  obtain ⟨x₀, hbx, hxL, hn₁, -, -, hsum₁, hsum₂⟩ :=
    TraceCovering.trace_covering (D := D.toDissection) F.hh0 rfl F.hhuR hu1 hb_pos hbL hint
      hstart hend ⟨(i1, m), Finset.mem_union_right _ he1, hedge1⟩
  have hx0 : 0 ≤ x₀ := hb_pos.le.trans hbx
  
  have hSeg : ∀ s : ℝ, 0 ≤ s → s ≤ x₀ → F.A + s • F.uR ∈ segment ℝ F.A (F.A + x₀ • F.uR) := by
    intro s hs1 hs2
    have h1 : segment ℝ F.A (F.A + x₀ • F.uR) = segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + x₀ • F.uR) := by
      rw [hA0]
    rw [h1, TraceCovering.segment_param, min_eq_left hx0, max_eq_right hx0]
    exact ⟨s, ⟨hs1, hs2⟩, rfl⟩
  
  set sF := (D.toDissection.lineChain (-F.h) (-(F.h F.A))).filter
    (fun e => (D.toDissection.tile e.1).edge e.2 ⊆ segment ℝ F.A (F.A + x₀ • F.uR)) with hsF
  have hmemF : (i1, m) ∈ sF := by
    refine Finset.mem_filter.mpr ⟨he1, ?_⟩
    show (D.tile i1).edge m ⊆ _
    rw [hedge1]
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hSeg _ hb_pos.le hbx)
  rw [← Finset.add_sum_erase sF _ hmemF] at hsum₂
  obtain ⟨P', Q', R', hPQR, -⟩ := sum_three_values (sF.erase (i1, m))
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
    (fun ε _ => edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2)
  have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by omega) 2
  set x0n : ℕ := P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 with hx0n
  have hx0cast : (x0n : ℝ) = x₀ := by
    rw [hx0n]; push_cast [Nat.cast_sub hee]
    simp only at hsum₂ hdist1
    rw [hdist1] at hsum₂
    linarith
  have hx0le : x0n ≤ f * (f ^ 2 - e ^ 2) := by
    have : (x0n : ℝ) ≤ ((f * (f ^ 2 - e ^ 2) : ℕ) : ℝ) := by
      rw [hx0cast]; push_cast [Nat.cast_sub hee]; exact hxL
    exact_mod_cast this
  
  haveI : Nonempty (Fin N × Fin 3) := ⟨(⟨0, D.toDissection.pos⟩, 0)⟩
  choose! εf hεf hεE using hpure
  have hEd : ∀ k < n, (D.tile (εf k).1).edge (εf k).2 =
        segment ℝ (F.A + ((k : ℝ) * (f : ℝ) ^ 2) • F.uR) (F.A + (((k : ℝ) + 1) * (f : ℝ) ^ 2) • F.uR) ∧
      openSegment ℝ ((D.tile (εf k).1).pts (εf k).2) ((D.tile (εf k).1).pts ((εf k).2 + 1)) =
        openSegment ℝ (F.A + ((k : ℝ) * (f : ℝ) ^ 2) • F.uR)
          (F.A + (((k : ℝ) + 1) * (f : ℝ) ^ 2) • F.uR) ∧
      dist ((D.tile (εf k).1).pts (εf k).2) ((D.tile (εf k).1).pts ((εf k).2 + 1)) = (f : ℝ) ^ 2 := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := edgeIs_data (hεE k hk)
    refine ⟨h1, h2, ?_⟩
    have hlt2 : (k : ℝ) * (f : ℝ) ^ 2 < ((k : ℝ) + 1) * (f : ℝ) ^ 2 := by linarith
    rw [h3, hrpt, hrpt, TraceCovering.dist_param hu1, max_eq_right hlt2.le, min_eq_left hlt2.le]
    ring
  set q := ⌊x₀ / (f : ℝ) ^ 2⌋₊ with hq
  have hq0 : 0 ≤ x₀ / (f : ℝ) ^ 2 := div_nonneg hx0 hc_pos.le
  have hq1 : (q : ℝ) * (f : ℝ) ^ 2 ≤ x₀ := by
    have := Nat.floor_le hq0; rwa [le_div_iff₀ hc_pos] at this
  have hq2 : x₀ < ((q : ℝ) + 1) * (f : ℝ) ^ 2 := by
    have := Nat.lt_floor_add_one (x₀ / (f : ℝ) ^ 2); rwa [div_lt_iff₀ hc_pos] at this
  by_cases hqn : q < n
  · 
    have hxq : x₀ = (q : ℝ) * (f : ℝ) ^ 2 := by
      by_contra hne
      have hlt : (q : ℝ) * (f : ℝ) ^ 2 < x₀ := lt_of_le_of_ne hq1 (Ne.symm hne)
      apply hn₁
      refine ⟨εf q, hεf q hqn, ?_⟩
      have hlt2 : (q : ℝ) * (f : ℝ) ^ 2 < ((q : ℝ) + 1) * (f : ℝ) ^ 2 := by linarith
      rw [(hEd q hqn).2.1, TraceCovering.openSegment_param hlt2.ne, min_eq_left hlt2.le,
        max_eq_right hlt2.le]
      exact ⟨x₀, ⟨hlt, hq2⟩, rfl⟩
    have hx0q : x0n = q * f ^ 2 := by
      have : (x0n : ℝ) = ((q * f ^ 2 : ℕ) : ℝ) := by rw [hx0cast, hxq]; push_cast; ring
      exact_mod_cast this
    exact ⟨x0n, q, 0, 0, 0, P', Q' + 1, R', hqn.le, fun _ => ⟨rfl, rfl, rfl⟩,
      by rw [hx0q]; ring, rfl, by omega, hx0le⟩
  · 
    have hnq : (n : ℝ) * (f : ℝ) ^ 2 ≤ x₀ := by
      have : (n : ℝ) ≤ q := by exact_mod_cast (not_lt.mp hqn)
      exact le_trans (mul_le_mul_of_nonneg_right this hc_pos.le) hq1
    set sN := (D.toDissection.lineChain F.h (F.h F.A)).filter
      (fun e => (D.toDissection.tile e.1).edge e.2 ⊆ segment ℝ F.A (F.A + x₀ • F.uR)) with hsN
    obtain ⟨C, hC⟩ : ∃ C : Finset (Fin N × Fin 3), C = (Finset.range n).image εf := ⟨_, rfl⟩
    have hinj : Set.InjOn εf (Finset.range n : Set ℕ) := by
      intro k hk k' hk' heq
      have hk1 : k < n := Finset.mem_range.mp hk
      have hk1' : k' < n := Finset.mem_range.mp hk'
      have hE := hεE k hk1
      rw [heq] at hE
      have hE' := hεE k' hk1'
      unfold EdgeIs at hE hE'
      rw [hE] at hE'
      rw [Set.pair_eq_pair_iff, hrpt, hrpt, hrpt, hrpt] at hE'
      rcases hE' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · have := TraceCovering.lm_injective hu0 h1
        have : (k : ℝ) = k' := mul_right_cancel₀ hc_pos.ne' this
        exact_mod_cast this
      · have e1 := TraceCovering.lm_injective hu0 h1
        have e2 := TraceCovering.lm_injective hu0 h2
        linarith
    have hCsub : C ⊆ sN := by
      intro ε hε
      rw [hC] at hε
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hε
      have hk' := Finset.mem_range.mp hk
      refine Finset.mem_filter.mpr ⟨hεf k hk', ?_⟩
      show (D.tile (εf k).1).edge (εf k).2 ⊆ _
      rw [(hEd k hk').1]
      have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * (f : ℝ) ^ 2 := by positivity
      have hk1 : ((k : ℝ) + 1) * (f : ℝ) ^ 2 ≤ x₀ :=
        le_trans (mul_le_mul_of_nonneg_right hkR hc_pos.le) hnq
      exact (convex_segment _ _).segment_subset (hSeg _ hk0 (by linarith))
        (hSeg _ (by positivity) hk1)
    have hsumC : ∑ ε ∈ C, dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1))
        = (n : ℝ) * (f : ℝ) ^ 2 := by
      rw [hC, Finset.sum_image hinj]
      rw [Finset.sum_congr rfl (fun k hk => (hEd k (Finset.mem_range.mp hk)).2.2)]
      simp
    rw [← Finset.sum_sdiff hCsub, hsumC] at hsum₁
    obtain ⟨ta, tb, tc, hT, -⟩ := sum_three_values (sN \ C)
      (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
      ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
      (fun ε _ => edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2)
    have hnear : n * f ^ 2 + (ta * (e * f) + tb * (f ^ 2 - e ^ 2) + tc * f ^ 2) = x0n := by
      have : ((n * f ^ 2 + (ta * (e * f) + tb * (f ^ 2 - e ^ 2) + tc * f ^ 2) : ℕ) : ℝ)
          = (x0n : ℝ) := by
        rw [hx0cast]; push_cast [Nat.cast_sub hee]
        linarith
      exact_mod_cast this
    exact ⟨x0n, n, ta, tb, tc, P', Q' + 1, R', le_rfl, fun h => absurd h (lt_irrefl n),
      hnear, rfl, by omega, hx0le⟩

theorem chain_point_pierced (F : HFrame D e f α β γ) (k : ℕ) (hk1 : 1 ≤ k)
    (hkL : (k : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hpure : ∀ i < k, ∃ ε ∈ F.near,
      EdgeIs D ε (F.rpt ((i : ℝ) * (f : ℝ) ^ 2)) (F.rpt (((i : ℝ) + 1) * (f : ℝ) ^ 2))) :
    TraceCovering.Straddled D.toDissection (-F.h) (-(F.h F.A))
      (F.A + ((k : ℝ) * (f : ℝ) ^ 2) • F.uR) := by
  classical
  by_contra hns
  have hef := F.hef
  have he := F.he
  have hu1 : ‖F.uR‖ = 1 := F.huR
  have hu0 : F.uR ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hgd₂ : ∀ y, (-F.h) y = -(F.h F.A) ↔ F.h y = F.h F.A := TraceCovering.neg_iff
  have hh' : (-F.h : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => F.hh0 (neg_eq_zero.mp h)
  have hfR : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have hefR : (e : ℝ) < f := by exact_mod_cast (show e < f by omega)
  have heR : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hb_pos : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hc_pos : (0 : ℝ) < (f : ℝ) ^ 2 := by positivity
  have hA0 : F.A + (0 : ℝ) • F.uR = F.A := by rw [zero_smul, add_zero]
  have hrpt : ∀ t : ℝ, F.rpt t = F.A + t • F.uR := fun t => rfl
  set t : ℝ := (k : ℝ) * (f : ℝ) ^ 2 with ht
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have ht0 : 0 ≤ t := by positivity
  
  have hint : ∀ x ∈ Set.Ioo 0 t, F.A + x • F.uR ∈ interior D.target.carrier := fun x hx =>
    F.hrint x hx.1 (lt_trans hx.2 hkL)
  
  haveI : Nonempty (Fin N × Fin 3) := ⟨(⟨0, D.toDissection.pos⟩, 0)⟩
  choose! εf hεf hεE using hpure
  have hwall : ∀ x ∈ Set.Ioo 0 t, ∀ i, F.A + x • F.uR ∉ interior (D.tile i).carrier := by
    intro x hx i
    set q := ⌊x / (f : ℝ) ^ 2⌋₊ with hq
    have hq0 : 0 ≤ x / (f : ℝ) ^ 2 := div_nonneg hx.1.le hc_pos.le
    have hq1 : (q : ℝ) * (f : ℝ) ^ 2 ≤ x := by
      have := Nat.floor_le hq0; rwa [le_div_iff₀ hc_pos] at this
    have hq2 : x < ((q : ℝ) + 1) * (f : ℝ) ^ 2 := by
      have := Nat.lt_floor_add_one (x / (f : ℝ) ^ 2); rwa [div_lt_iff₀ hc_pos] at this
    have hqk : q < k := by
      have h1 : (q : ℝ) * (f : ℝ) ^ 2 < (k : ℝ) * (f : ℝ) ^ 2 := lt_of_le_of_lt hq1 hx.2
      exact_mod_cast lt_of_mul_lt_mul_right h1 hc_pos.le
    obtain ⟨hE1, -, -⟩ := edgeIs_data (hεE q hqk)
    have hmem : F.A + x • F.uR ∈ (D.tile (εf q).1).edge (εf q).2 := by
      rw [hE1, hrpt, hrpt, TraceCovering.segment_param]
      have hlt2 : (q : ℝ) * (f : ℝ) ^ 2 < ((q : ℝ) + 1) * (f : ℝ) ^ 2 := by linarith
      rw [min_eq_left hlt2.le, max_eq_right hlt2.le]
      exact ⟨x, ⟨hq1, hq2.le⟩, rfl⟩
    exact D.toDissection.edge_point_not_interior hmem i
  
  have hback : ∀ s : ℝ, s < 0 → F.A + s • F.uR ∉ D.target.carrier := by
    intro s hs
    obtain ⟨kA, hkA⟩ := MarchInduction.mem_range_of_eq F.htarget (Set.mem_insert _ _)
    have htpos' : 0 < t := by rw [ht]; exact mul_pos (by linarith) hc_pos
    have hv : (t / 2) • F.uR ≠ 0 := smul_ne_zero (by positivity) hu0
    have hin : D.target.pts kA + (t / 2) • F.uR ∈ D.target.carrier := by
      have htpos : 0 < t := by rw [ht]; exact mul_pos (by linarith) hc_pos
      rw [hkA]; exact interior_subset (hint (t / 2) ⟨by positivity, by linarith⟩)
    have := TraceCovering.vertex_ray_out D.target kA hv hin (t := s / (t / 2))
      (div_neg_of_neg_of_pos hs (by positivity))
    rwa [hkA, smul_smul, div_mul_cancel₀ _ (by positivity)] at this
  have hstart := TraceCovering.not_straddled_of_outside_before (D := D.toDissection) (g := -F.h)
    (d := -(F.h F.A)) hgd₂ F.hh0 rfl F.hhuR hu0 (x₀ := 0) hback
  
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hh' hgd₂ F.hh0 rfl F.hhuR hu1 ht0
    hint hwall hstart hns
  
  obtain ⟨i1, hi1⟩ := F.hT1
  set Bp := F.A + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • F.uR with hBp
  set Rf := F.A + (1 / (f : ℝ)) • (F.R - F.A) with hRf
  obtain ⟨kA1, hkA1⟩ := MarchInduction.mem_range_of_eq hi1 (Set.mem_insert _ _)
  have hfin1 : kA1 + 2 + 1 = kA1 := by fin_cases kA1 <;> rfl
  have hfin2 : kA1 + 2 + 2 = kA1 + 1 := by fin_cases kA1 <;> rfl
  obtain ⟨m, hm01, hm2⟩ : ∃ m : Fin 3,
      (((D.tile i1).pts m = F.A ∧ (D.tile i1).pts (m + 1) = Bp) ∨
        ((D.tile i1).pts m = Bp ∧ (D.tile i1).pts (m + 1) = F.A)) ∧
      (D.tile i1).pts (m + 2) = Rf := by
    rcases MarchInduction.vertex_data_of_range hi1 hkA1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨kA1, Or.inl ⟨hkA1, h1⟩, h2⟩
    · exact ⟨kA1 + 2, Or.inr ⟨h2, by rw [hfin1, hkA1]⟩, by rw [hfin2, h1]⟩
  have hhB : F.h Bp = F.h F.A := TraceCovering.f_param rfl F.hhuR _
  have hhRf : F.h F.A < F.h Rf := by
    rw [hRf, map_add, map_smul, map_sub, smul_eq_mul]
    have := F.hhR
    have : 0 < 1 / (f : ℝ) * (F.h F.R - F.h F.A) := mul_pos (by positivity) (by linarith)
    linarith
  have he1 : (i1, m) ∈ D.toDissection.lineChain (-F.h) (-(F.h F.A)) := by
    rw [Dissection.mem_lineChain]
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    refine ⟨?_, ?_, fun i => ?_⟩
    · rcases hm01 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hhB]
    · rcases hm01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hhB]
    · rcases h3 i m with rfl | rfl | rfl
      · rcases hm01 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hhB]
      · rcases hm01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hhB]
      · rw [hm2]; simp only [LinearMap.neg_apply, neg_le_neg_iff]; exact hhRf.le
  have hedge1 : (D.tile i1).edge m = segment ℝ F.A Bp := by
    rw [Tri.edge]
    rcases hm01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact segment_symm ℝ _ _
  have hdist1 : dist ((D.tile i1).pts m) ((D.tile i1).pts (m + 1)) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    have hdb : dist F.A Bp = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rw [hBp, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
        Real.norm_of_nonneg hb_pos.le]
    rcases hm01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hdb
    · rw [dist_comm]; exact hdb
  have hbt : (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ≤ t := by nlinarith
  have hBseg : Bp ∈ segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + t • F.uR) := by
    rw [TraceCovering.segment_param, min_eq_left ht0, max_eq_right ht0]
    exact ⟨_, ⟨hb_pos.le, hbt⟩, rfl⟩
  have hAseg : F.A ∈ segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + t • F.uR) := by
    convert left_mem_segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + t • F.uR) using 1
    exact hA0.symm
  set sF := (D.toDissection.lineChain (-F.h) (-(F.h F.A))).filter
    (fun e => (D.toDissection.tile e.1).edge e.2 ⊆
      segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + t • F.uR)) with hsF
  have hmemF : (i1, m) ∈ sF := by
    refine Finset.mem_filter.mpr ⟨he1, ?_⟩
    show (D.tile i1).edge m ⊆ _
    rw [hedge1]
    exact (convex_segment _ _).segment_subset hAseg hBseg
  rw [← Finset.add_sum_erase sF _ hmemF] at hsum
  obtain ⟨P', Q', R', hPQR, -⟩ := sum_three_values (sF.erase (i1, m))
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
    (fun ε _ => edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2)
  have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hnat : P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 = k * f ^ 2 := by
    have : ((P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 : ℕ) : ℝ)
        = ((k * f ^ 2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hee]
      simp only at hsum hdist1
      rw [hdist1] at hsum
      linarith
    exact_mod_cast this
  
  have hkf : k < f := by
    have h1 : (k : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * (f : ℝ) ^ 2 := by nlinarith
    exact_mod_cast lt_of_mul_lt_mul_right h1 hc_pos.le
  have := Inflation.c_side_no_b e f (f ^ 2 - e ^ 2) k P' (Q' + 1) R' (by omega) (by omega) F.hco
    (by omega) hkf hnat
  omega

theorem V_pierced (F : HFrame D e f α β γ) :
    TraceCovering.Straddled D.toDissection (-F.h) (-(F.h F.A)) F.V := by
  classical
  have hef := F.hef
  have he := F.he
  obtain ⟨i2, hi2⟩ := F.hT2
  obtain ⟨kA, hkA⟩ := MarchInduction.mem_range_of_eq hi2 (Set.mem_insert _ _)
  have hfin1 : kA + 2 + 1 = kA := by fin_cases kA <;> rfl
  have hfin2 : kA + 2 + 2 = kA + 1 := by fin_cases kA <;> rfl
  obtain ⟨m, hm01, hm2⟩ : ∃ m : Fin 3,
      (((D.tile i2).pts m = F.A ∧ (D.tile i2).pts (m + 1) = F.V) ∨
        ((D.tile i2).pts m = F.V ∧ (D.tile i2).pts (m + 1) = F.A)) ∧
      (D.tile i2).pts (m + 2) = F.P := by
    rcases MarchInduction.vertex_data_of_range hi2 hkA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨kA, Or.inl ⟨hkA, h1⟩, h2⟩
    · exact ⟨kA + 2, Or.inr ⟨h2, by rw [hfin1, hkA]⟩, by rw [hfin2, h1]⟩
  have hhV : F.h F.V = F.h F.A := by rw [F.hV]; exact TraceCovering.f_param rfl F.hhuR _
  have hnear : (i2, m) ∈ F.near := by
    show (i2, m) ∈ D.toDissection.lineChain F.h (F.h F.A)
    rw [Dissection.mem_lineChain]
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    refine ⟨?_, ?_, fun i => ?_⟩
    · rcases hm01 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hhV]
    · rcases hm01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hhV]
    · rcases h3 i m with rfl | rfl | rfl
      · rcases hm01 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hhV]
      · rcases hm01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hhV]
      · rw [hm2]; exact F.hhP.le
  have hpure : ∀ i : ℕ, i < 1 → ∃ ε ∈ F.near,
      EdgeIs D ε (F.rpt ((i : ℝ) * (f : ℝ) ^ 2)) (F.rpt (((i : ℝ) + 1) * (f : ℝ) ^ 2)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨(i2, m), hnear, ?_⟩
    have e0 : F.rpt (((0 : ℕ) : ℝ) * (f : ℝ) ^ 2) = F.A := by
      show F.A + (((0 : ℕ) : ℝ) * (f : ℝ) ^ 2) • F.uR = F.A; simp
    have e1 : F.rpt ((((0 : ℕ) : ℝ) + 1) * (f : ℝ) ^ 2) = F.V := by
      show F.A + ((((0 : ℕ) : ℝ) + 1) * (f : ℝ) ^ 2) • F.uR = F.V; rw [F.hV]; simp
    unfold EdgeIs
    rw [e0, e1]
    rcases hm01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact Set.pair_comm _ _
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast hef
  have hkL : ((1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
    have h1 : (f : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
    have hf0 : (0 : ℝ) < f := by linarith
    push_cast
    nlinarith
  have := chain_point_pierced F 1 le_rfl hkL hpure
  rwa [show F.A + (((1 : ℕ) : ℝ) * (f : ℝ) ^ 2) • F.uR = F.V by rw [F.hV]; simp] at this

theorem r3_assembly (F : HFrame D e f α β γ) (n : ℕ) (hn : n = nStar f (f ^ 2 - e ^ 2))
    (hpure : ∀ k < n, ∃ ε ∈ F.near,
      EdgeIs D ε (F.rpt ((k : ℝ) * (f : ℝ) ^ 2)) (F.rpt (((k : ℝ) + 1) * (f : ℝ) ^ 2)))
    (hd : dStar f (f ^ 2 - e ^ 2) < f ^ 2 - e ^ 2) : False := by
  obtain ⟨x0, j, ta, tb, tc, na, nb, nc, hj, hshort, hnear, hfar, hnb, hx0⟩ :=
    ray_whole_edge_runs F n hn hpure
  have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by have := F.hef; omega) 2
  subst hn
  exact r3_arith F.hco F.he F.hef (by omega) hj hshort hnear hfar hnb hx0 hd

theorem corners_at_pprime (F : HFrame D e f α β γ) (hK : Present D F.K) :
    ∃ i2 i3 k : Fin N, i2 ≠ i3 ∧ (D.tile i2).localAngle F.P = γ ∧
      (D.tile i3).localAngle F.P = γ ∧ (D.tile k).localAngle F.P = β := by
  obtain ⟨hab, hac, hbc⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have hloc := fun {i : Fin N} {P Q R : Plane} (hr : Set.range (D.tile i).pts = {P, Q, R}) =>
    localAngle_of_rangeE D hab hac hbc F.hM.hs0 F.hM.hs1 F.hM.hs2 F.hM.hα' F.hM.hβ' F.hM.hγ' hr
  have hf2 : (0 : ℝ) ≤ (f : ℝ) ^ 2 := by positivity
  have hAV : dist F.A F.V = (f : ℝ) ^ 2 := by rw [F.hV]; exact dist_self_add_unit F.huR hf2
  have hAJ : dist F.A (F.A + ((f : ℝ) ^ 2) • F.uL) = (f : ℝ) ^ 2 := dist_self_add_unit F.huL hf2
  obtain ⟨i2, h2⟩ := F.hT2
  obtain ⟨i3, h3⟩ := F.hT3
  obtain ⟨k, hk⟩ := hK
  have h2' : Set.range (D.tile i2).pts = {F.P, F.A, F.V} := by
    rw [h2]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h3' : Set.range (D.tile i3).pts = {F.P, F.A, F.A + ((f : ℝ) ^ 2) • F.uL} := by
    rw [h3]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hk' : Set.range (D.tile k).pts = {F.P, F.V, F.V + F.P - F.A} := by
    rw [hk]; unfold K; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hVQ : dist F.V (F.V + F.P - F.A) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    rw [← F.hAP, dist_comm F.V, dist_comm F.A F.P, dist_eq_norm, dist_eq_norm]
    congr 1; abel
  refine ⟨i2, i3, k, ?_, (hloc h2').2.2 hAV, (hloc h3').2.2 hAJ, (hloc hk').2.1 hVQ⟩
  
  intro heq
  subst heq
  have hVmem : F.V ∈ ({F.A, F.P, F.A + ((f : ℝ) ^ 2) • F.uL} : Set Plane) := by
    rw [← h3, h2]; simp
  have hef := F.hef
  have he := F.he
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast hef
  have hfpos : (0 : ℝ) < f := by linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hVmem
  rcases hVmem with hVA | hVP | hVJ
  · rw [hVA, dist_self] at hAV; nlinarith
  · have := F.hVP; rw [hVP, dist_self] at this; nlinarith
  · 
    have huRL : F.uR = F.uL := by
      have h' : ((f : ℝ) ^ 2) • F.uR = ((f : ℝ) ^ 2) • F.uL := by
        have := hVJ; rw [F.hV] at this; exact add_left_cancel this
      exact smul_right_injective _ (by positivity : ((f : ℝ) ^ 2) ≠ 0) h'
    have hJ3 : F.A + ((f : ℝ) ^ 3) • F.uL ∈ D.target.carrier := by
      apply subset_convexHull ℝ _
      rw [F.htarget]; simp
    apply F.hrbase ((f : ℝ) * (e : ℝ) ^ 2) (by positivity)
    have : F.A + ((f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + (f : ℝ) * (e : ℝ) ^ 2) • F.uR
        = F.A + ((f : ℝ) ^ 3) • F.uL := by
      rw [huRL]; congr 2; ring
    rw [this]; exact hJ3

end HFrame

end Erdos634.Draft.HalfTurnR3R4Glue
end PackMod_39_01

section PackMod_39_02
namespace Erdos634.MarchCompose

open Erdos634.Geometry Erdos634.CertCoord Set
open Erdos634.MarchCoords Erdos634.MarchKills Erdos634.MarchKillsFan Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord Erdos634.RunPartition
  Erdos634.RunPartition.CSlot Erdos634.DissectionMap

section capM
variable {f : ℝ} (hf : 2 ≤ f) (x₀ : ℝ)
include hf

theorem capM_far_eq : mkPt (x₀ - (f ^ 2 - 1) - 1 / 2) (hB f)
    = AffineMap.lineMap (Vpt x₀) (Apt x₀ f) (f ^ 2 / (f ^ 2 - 1)) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  simp only [Vpt, Apt, lineMap_mkPt, hC, hB]
  exact mkPt_congr (by unfold dBG; field_simp; ring) (by field_simp; ring)

theorem A_mem_capM_edge :
    Apt x₀ f ∈ segment ℝ (Vpt x₀) (mkPt (x₀ - (f ^ 2 - 1) - 1 / 2) (hB f)) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  rw [segment_eq_image_lineMap]
  refine ⟨(f ^ 2 - 1) / f ^ 2, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · simp only [Vpt, Apt, lineMap_mkPt, hC, hB]
    exact mkPt_congr (by unfold dBG; field_simp; ring) (by field_simp; ring)

theorem A'_mem_capM_edge :
    Apt' x₀ f ∈ segment ℝ (Vpt x₀) (mkPt (x₀ - (f ^ 2 - 1) - 1 / 2) (hB f)) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have h2 : (0:ℝ) < 2 * f ^ 2 - 1 := by nlinarith
  rw [segment_eq_image_lineMap]
  refine ⟨(2 * f ^ 2 - 1) / (2 * f ^ 2), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · simp only [Vpt, Apt', lineMap_mkPt, hB]
    exact mkPt_congr (by field_simp; ring) (by field_simp; ring)

end capM

theorem bCapM_dies_of_blocks {N : ℕ} (D : Dissection N) {f : ℝ} (hf : 2 ≤ f) (x₀ : ℝ)
    {l m : Fin N} (hl : Set.range (D.tile l).pts = bCapMSet x₀ f)
    (hm : openSegment ℝ (Apt x₀ f) (Apt' x₀ f) ⊆ interior (D.tile m).carrier) : False := by
  set W := mkPt (x₀ - (f ^ 2 - 1) - 1 / 2) (hB f) with hW
  have hl' : Set.range (D.tile l).pts = {Vpt x₀, W, mkPt (x₀ - 1 / 2) (hB f)} := by
    rw [hl]; unfold bCapMSet; exact triple_swap
  obtain ⟨k, hk, -⟩ := edge_index_of_range hl'
  have hVW : segment ℝ (Vpt x₀) W ⊆ (D.tile l).edge k := by
    rcases hk with h | h
    · rw [h]
    · rw [h, segment_symm]
  have hsub : segment ℝ (Apt x₀ f) (Apt' x₀ f) ⊆ segment ℝ (Vpt x₀) W :=
    (convex_segment _ _).segment_subset (A_mem_capM_edge hf x₀) (A'_mem_capM_edge hf x₀)
  have hy : (1 / 2 : ℝ) • Apt x₀ f + (1 / 2 : ℝ) • Apt' x₀ f
      ∈ openSegment ℝ (Apt x₀ f) (Apt' x₀ f) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  exact D.edge_point_not_interior (hVW (hsub (openSegment_subset_segment ℝ _ _ hy))) m (hm hy)

theorem bCapM_dies {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf : 2 ≤ f) (x₀ : ℝ)
    {l m : Fin N} (hl : Set.range (D.tile l).pts = bCapMSet x₀ f)
    (hm : FillerAtB D f x₀ (by linarith) m) : False :=
  bCapM_dies_of_blocks D.toDissection hf x₀ hl (filler_blocks D hf x₀ hm)

noncomputable def negX : Plane →ₗ[ℝ] Plane where
  toFun p := mkPt (-(p 0)) (p 1)
  map_add' := by intro a b; apply plane_ext <;> simp <;> ring
  map_smul' := by intro c a; apply plane_ext <;> simp

theorem negX_apply (p : Plane) : negX p = mkPt (-(p 0)) (p 1) := rfl

theorem negX_involutive : Function.Involutive negX := by
  intro p; apply plane_ext <;> simp [negX_apply]

noncomputable def negXEquiv : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofInvolutive negX negX_involutive

theorem negXEquiv_apply (p : Plane) : negXEquiv p = mkPt (-(p 0)) (p 1) := rfl

noncomputable def negXIso : Plane ≃ₗᵢ[ℝ] Plane :=
  negXEquiv.isometryOfInner (by
    intro x y
    simp only [negXEquiv_apply, PiLp.inner_apply, Fin.sum_univ_two, mkPt_zero, mkPt_one,
      RCLike.inner_apply, conj_trivial]
    ring)

theorem negXIso_apply (p : Plane) : negXIso p = mkPt (-(p 0)) (p 1) := by
  simp only [negXIso, LinearEquiv.coe_isometryOfInner, negXEquiv_apply]

noncomputable def reflX (L : ℝ) : Plane ≃ᵃⁱ[ℝ] Plane :=
  AffineIsometryEquiv.mk' (fun p => mkPt (L - p 0) (p 1)) negXIso 0 (by
    intro p
    apply plane_ext
    · simp [negXIso_apply]; ring
    · simp [negXIso_apply])

@[simp] theorem reflX_apply (L x y : ℝ) : reflX L (mkPt x y) = mkPt (L - x) y := by
  simp [reflX]

@[simp] theorem reflX_toAffineEquiv_apply (L x y : ℝ) :
    (reflX L).toAffineEquiv (mkPt x y) = mkPt (L - x) y := by
  rw [AffineIsometryEquiv.coe_toAffineEquiv]; exact reflX_apply L x y

theorem mapTri_range (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) :
    Set.range (mapTri e T).pts = e '' Set.range T.pts := by
  simp only [mapTri]; exact Set.range_comp _ _

theorem image_triple (g : Plane → Plane) (A B C : Plane) :
    g '' ({A, B, C} : Set Plane) = {g A, g B, g C} := by
  simp only [Set.image_insert_eq, Set.image_singleton]

noncomputable def retarget {N : ℕ} (D : Dissection N) (T : Tri)
    (h : T.carrier = D.target.carrier) : Dissection N where
  target := T
  tile := D.tile
  covers := D.covers.trans h.symm
  interiors_disjoint := D.interiors_disjoint

theorem reflTarget_carrier {f : ℝ} (hf : 1 < f) :
    (mapTri (reflX (baseLen 1 f)).toAffineEquiv (baseBetaTarget 1 f one_pos hf)).carrier
      = (baseBetaTarget 1 f one_pos hf).carrier := by
  simp only [Tri.carrier]
  congr 1
  rw [mapTri_range, range_pts_eq, image_triple]
  simp only [baseBetaTarget_pts₀, baseBetaTarget_pts₁, baseBetaTarget_pts₂,
    reflX_toAffineEquiv_apply, sub_zero, sub_self]
  rw [Set.insert_comm]
  exact triple_congr rfl rfl (mkPt_congr (by ring) rfl)

noncomputable def reflCD {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf : 1 < f)
    (htgt : D.target = baseBetaTarget 1 f one_pos hf) : CongruentDissection N where
  toDissection := retarget (mapDissection (reflX (baseLen 1 f)).toAffineEquiv D.toDissection)
    (baseBetaTarget 1 f one_pos hf)
    (by rw [mapDissection_target, htgt]; exact (reflTarget_carrier hf).symm)
  model := D.model
  tiles_congruent := fun i => (D.tiles_congruent i).map_left (reflX (baseLen 1 f))

theorem reflCD_target {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf : 1 < f)
    (htgt : D.target = baseBetaTarget 1 f one_pos hf) :
    (reflCD D hf htgt).target = baseBetaTarget 1 f one_pos hf := rfl

theorem reflCD_range {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf : 1 < f)
    (htgt : D.target = baseBetaTarget 1 f one_pos hf) (i : Fin N) :
    Set.range ((reflCD D hf htgt).tile i).pts
      = (reflX (baseLen 1 f)).toAffineEquiv '' Set.range (D.tile i).pts :=
  mapTri_range _ _

theorem reflCD_modelData {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 1 < f)
    (htgt : D.target = baseBetaTarget 1 f one_pos hf) (hM : ModelData D f α β γ) :
    ModelData (reflCD D hf htgt) f α β γ :=
  ⟨hM.hs0, hM.hs1, hM.hs2, hM.hα', hM.hβ', hM.hγ'⟩

theorem cslot'_gb_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {X : ℝ} (hX : f ≤ X) (hXL : X + f ^ 2 ≤ baseLen 1 f) {i l m : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (cSlotTile' X f (by linarith)).pts)
    (hl : Set.range (D.tile l).pts = bCapSet X f ∨ Set.range (D.tile l).pts = bOverSet X f)
    (hm : Set.range (D.tile m).pts = flushMSet (X + f ^ 2) f ∨
          Set.range (D.tile m).pts = offsetMSet (X + f ^ 2) f) : False := by
  have hf1 : 1 < f := by linarith
  have hi' : Set.range ((reflCD D hf1 htgt).tile i).pts
      = Set.range (cSlotTile (baseLen 1 f - X - f ^ 2) f hf1).pts := by
    rw [reflCD_range, hi, range_cSlotTile', image_triple, range_cSlotTile]
    simp only [reflX_toAffineEquiv_apply]
    rw [Set.insert_comm]
    exact triple_congr (mkPt_congr (by ring) rfl) (mkPt_congr (by ring) rfl)
      (mkPt_congr (by ring) rfl)
  have hm' : FillerAtB (reflCD D hf1 htgt) f (baseLen 1 f - X) hf1 m := by
    unfold FillerAtB
    rw [reflCD_range, flush_at hf1, offset_at hf1]
    rcases hm with h | h
    · left
      rw [h]; unfold flushMSet; rw [image_triple]
      simp only [reflX_toAffineEquiv_apply]
      exact triple_congr (mkPt_congr (by ring) rfl) (mkPt_congr (by ring) rfl)
        (mkPt_congr (by ring) rfl)
    · right
      rw [h]; unfold offsetMSet; rw [image_triple]
      simp only [reflX_toAffineEquiv_apply]
      rw [Set.pair_comm]
      exact triple_congr (mkPt_congr (by ring) rfl) (mkPt_congr (by ring) rfl)
        (mkPt_congr (by ring) rfl)
  have hx : f ^ 2 ≤ baseLen 1 f - X := by linarith
  have hL : baseLen 1 f - X + f ≤ baseLen 1 f := by linarith
  have hM' := reflCD_modelData D hf1 htgt hM
  have hi'' : Set.range ((reflCD D hf1 htgt).tile i).pts
      = Set.range (cSlotTile (baseLen 1 f - X - f ^ 2) f (by linarith)).pts := hi'
  rcases hl with h | h
  · refine bCapM_dies (reflCD D hf1 htgt) hf (baseLen 1 f - X) (l := l) ?_ hm'
    rw [reflCD_range, h]; unfold bCapSet bCapMSet; rw [image_triple]
    simp only [reflX_toAffineEquiv_apply]
    exact triple_congr rfl (mkPt_congr (by ring) rfl) (mkPt_congr (by ring) rfl)
  · refine bOverM_dies (reflCD D hf1 htgt) hf hn hn3 rfl hM' hx hL hi'' (l := l) ?_ hm'
    rw [reflCD_range, h]; unfold bOverSet bOverMSet; rw [image_triple]
    simp only [reflX_toAffineEquiv_apply]
    exact triple_congr rfl (mkPt_congr (by ring) rfl) (mkPt_congr (by ring) rfl)

theorem bg_run_to_end_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : 1 ≤ r)
    (hfit : t + r * f = baseLen 1 f) (hrun : LaysARun D f t r)
    (hbase : ∃ i, Set.range (D.tile i).pts = Set.range (aTileBG t f (by linarith)).pts) :
    False := by
  have hf1 : 1 < f := by linarith
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have hr1 : r = 1 := by omega
    subst hr1
    obtain ⟨i, hi⟩ := hbase
    obtain ⟨k, hk⟩ := mem_range_of_eq hi (by rw [range_aTileBG]; right; right; rfl)
    have hmem := pts_mem_target D.toDissection i k
    rw [hk, htgt] at hmem
    have ht' : t = baseLen 1 f - f := by push_cast at hfit; linarith
    rw [ht'] at hmem
    exact bg_apex_last_outside hf1 hmem
  · have hnL : t + r * f ≤ baseLen 1 f := hfit.le
    have hMk := run_rigid D hf htgt hM hA.hα hA.hβ hA.hαβ hA.hγdef hA.hrel hA.hirr ht hnL hrun hbase
      (r - 2) (by omega)
    obtain ⟨i, hi⟩ := hMk.1 (r - 2) le_rfl
    obtain ⟨k, hk⟩ := mem_range_of_eq hi (by rw [range_aTileBG]; right; right; rfl)
    have hmem := pts_mem_target D.toDissection i k
    rw [hk, htgt] at hmem
    have ht' : t + ((r - 2 : ℕ) : ℝ) * f = baseLen 1 f - 2 * f := by
      rw [Nat.cast_sub hr2]; push_cast; linarith
    rw [ht'] at hmem
    exact bg_apex_second_to_last_outside hf1 hmem

theorem run_first {N : ℕ} (D : CongruentDissection N) {f t : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrun : LaysARun D f t r) :
    ∃ (i : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile i).pts k = mkPt t 0 ∧
      (D.tile i).pts m = mkPt (t + f) 0 := by
  obtain ⟨i, k, m, hkm, hk, hm⟩ := hrun 0 (by omega)
  exact ⟨i, k, m, hkm, by rw [hk]; congr 1; simp, by rw [hm]; congr 1; simp⟩

theorem cslot_then_run_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {x₀ : ℝ} (hx : f ^ 2 + f ≤ x₀) {r : ℕ} (hr : 1 ≤ r)
    (hfit : x₀ + r * f = baseLen 1 f) (hrun : LaysARun D f x₀ r) {i : Fin N}
    (hc : (Set.range (D.tile i).pts = Set.range (cSlotTile (x₀ - f ^ 2) f (by linarith)).pts ∧
            ∃ m, FillerAtB D f x₀ (by linarith) m) ∨
          (Set.range (D.tile i).pts = Set.range (cSlotTile' (x₀ - f ^ 2) f (by linarith)).pts ∧
            ∃ m, Set.range (D.tile m).pts = bCapSet (x₀ - f ^ 2) f ∨
                 Set.range (D.tile m).pts = bOverSet (x₀ - f ^ 2) f)) : False := by
  have hf0 : (0:ℝ) < f := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrf : f ≤ r * f := by nlinarith
  have hx0 : 0 < x₀ := by nlinarith
  have hxL : x₀ < baseLen 1 f := by linarith
  have hxf : x₀ + f ≤ baseLen 1 f := by linarith
  obtain ⟨j, k, m', hkm, hk, hm'⟩ := run_first D hr hrun
  rcases hc with ⟨hi, m, hm⟩ | ⟨hi, m, hm⟩
  · rcases junction_c_a D hf htgt hM hA hx0 hxL hi hkm hk hm' with
      ⟨-, l, -, -, -, -, hcap | hover⟩ | ⟨hj, -⟩
    · exact bCapM_dies D hf x₀ hcap hm
    · exact bOverM_dies D hf hn hn3 htgt hM (by linarith) hxf hi hover hm
    · exact bg_run_to_end_dies D hf htgt hM hA hx0 hr hfit hrun ⟨j, hj⟩
  · rcases junction_c'_a D hf htgt hM hA hx0 hxL hi hkm hk hm' with
      ⟨-, l, -, -, -, -, hl⟩ | ⟨hj, -⟩
    · have hl' : Set.range (D.tile l).pts = flushMSet (x₀ - f ^ 2 + f ^ 2) f ∨
          Set.range (D.tile l).pts = offsetMSet (x₀ - f ^ 2 + f ^ 2) f := by
        rwa [show x₀ - f ^ 2 + f ^ 2 = x₀ by ring]
      exact cslot'_gb_dies D hf hn hn3 htgt hM (X := x₀ - f ^ 2) (by linarith) (by linarith)
        hi hm hl'
    · exact bg_run_to_end_dies D hf htgt hM hA hx0 hr hfit hrun ⟨j, hj⟩

theorem bslot'_then_run_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {Y : ℝ} (hY : 0 < Y) {r : ℕ} (hr : 1 ≤ r)
    (hfit : Y + (f ^ 2 - 1) + r * f = baseLen 1 f)
    (hrun : LaysARun D f (Y + (f ^ 2 - 1)) r) {i : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (bSlotTile' Y f (by linarith)).pts) : False := by
  have hf0 : (0:ℝ) < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrf : f ≤ r * f := by nlinarith
  obtain ⟨j, k, m, hkm, hk, hm⟩ := run_first D hr hrun
  have hi' : Set.range (D.tile i).pts
      = Set.range (bSlotTile' (Y + (f ^ 2 - 1) - (f ^ 2 - 1)) f (by linarith)).pts := by
    rw [hi]; congr 3; ring
  obtain ⟨hj, -⟩ := junction_b'_a D hf htgt hM hA (x₀ := Y + (f ^ 2 - 1)) (by linarith)
    (by linarith) hi' hkm hk hm
  exact bg_run_to_end_dies D hf htgt hM hA (by linarith) hr hfit hrun ⟨j, hj⟩

theorem bg_then_b_then_run_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {x₀ : ℝ} (hx0 : 0 < x₀) {q : ℕ} (hq : 1 ≤ q)
    (hrun2 : LaysARun D f x₀ q)
    (hbase : ∃ i, Set.range (D.tile i).pts = Set.range (aTileBG x₀ f (by linarith)).pts)
    {jb : Fin N} {kb mb : Fin 3} (hkmb : kb ≠ mb)
    (hkb : (D.tile jb).pts kb = mkPt (x₀ + q * f) 0)
    (hmb : (D.tile jb).pts mb = mkPt (x₀ + q * f + (f ^ 2 - 1)) 0)
    {r : ℕ} (hr : 1 ≤ r) (hfit : x₀ + q * f + (f ^ 2 - 1) + r * f = baseLen 1 f)
    (hrun3 : LaysARun D f (x₀ + q * f + (f ^ 2 - 1)) r) : False := by
  have hf0 : (0:ℝ) < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hqf : 0 ≤ (q:ℝ) * f := by positivity
  have hrf : f ≤ r * f := by nlinarith
  have hnL : x₀ + q * f ≤ baseLen 1 f := by linarith
  obtain ⟨-, i, hi⟩ := run_last_tile D hf htgt hM hA hx0 hq hnL hrun2 hbase
  have hi' : Set.range (D.tile i).pts
      = Set.range (aTileBG (x₀ + q * f - f) f (by linarith)).pts := hi
  obtain ⟨hjb, -⟩ := junction_a_b D hf htgt hM hA (x₀ := x₀ + q * f) (by linarith)
    (by linarith) hi' hkmb hkb hmb
  exact bslot'_then_run_dies D hf htgt hM hA (by linarith) hr hfit hrun3 hjb

theorem word_b_first_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {p q r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hpqr : p + q + r = n)
    (hrun1 : LaysARun D f 0 p)
    {jb : Fin N} {kb mb : Fin 3} (hkmb : kb ≠ mb)
    (hkb : (D.tile jb).pts kb = mkPt (p * f) 0)
    (hmb : (D.tile jb).pts mb = mkPt (p * f + (f ^ 2 - 1)) 0)
    (hrun2 : LaysARun D f (p * f + (f ^ 2 - 1)) q)
    {jc : Fin N} {kc mc : Fin 3} (hkmc : kc ≠ mc)
    (hkc : (D.tile jc).pts kc = mkPt (p * f + (f ^ 2 - 1) + q * f) 0)
    (hmc : (D.tile jc).pts mc = mkPt (p * f + (f ^ 2 - 1) + q * f + f ^ 2) 0)
    (hrun3 : LaysARun D f (p * f + (f ^ 2 - 1) + q * f + f ^ 2) r) : False := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (0:ℝ) ≤ q := by positivity
  have hpf : f ≤ p * f := by nlinarith
  have hqf : 0 ≤ (q:ℝ) * f := by positivity
  have hrf : f ≤ r * f := by nlinarith
  have hsum : (p:ℝ) + q + r = f := by rw [← hn]; exact_mod_cast hpqr
  have hL' := baseLen_one f
  have hfit : p * f + (f ^ 2 - 1) + q * f + f ^ 2 + r * f = baseLen 1 f := by
    rw [hL']; linear_combination f * hsum
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · 
    subst hq0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hkc hmc hrun3 hfit
    obtain ⟨-, ⟨i1, hi1⟩, -⟩ := first_run D hf htgt hM hA hp (by linarith) hrun1
    have hi1' : Set.range (D.tile i1).pts = Set.range (aTileBG (p * f - f) f hf1).pts := hi1
    obtain ⟨hjb, -⟩ := junction_a_b D hf htgt hM hA (x₀ := p * f) (by linarith) (by linarith)
      hi1' hkmb hkb hmb
    have hjb' : Set.range (D.tile jb).pts
        = Set.range (bSlotTile' (p * f + (f ^ 2 - 1) - (f ^ 2 - 1)) f hf1).pts := by
      rw [hjb]; congr 3; ring
    refine cslot_then_run_dies D hf hn hn3 htgt hM hA (x₀ := p * f + (f ^ 2 - 1) + f ^ 2)
      (by linarith) hr hfit hrun3 (i := jc) ?_
    rcases junction_b'_c D hf htgt hM hA (x₀ := p * f + (f ^ 2 - 1)) (by linarith) (by linarith)
      hjb' hkmc hkc hmc with ⟨hjc, l, -, -, -, -, hl⟩ | ⟨hjc, l, -, -, -, -, hl⟩
    · left
      refine ⟨by rw [hjc]; congr 3; ring, l, ?_⟩
      unfold FillerAtB
      rw [show p * f + (f ^ 2 - 1) + f ^ 2 - f ^ 2 - f = p * f + (f ^ 2 - 1) - f by ring]
      exact hl
    · right
      refine ⟨by rw [hjc]; congr 3; ring, l, ?_⟩
      rw [show p * f + (f ^ 2 - 1) + f ^ 2 - f ^ 2 = p * f + (f ^ 2 - 1) by ring]
      exact hl
  · 
    have hL : p * f + (f ^ 2 - 1) + q * f + f ^ 2 ≤ baseLen 1 f := by linarith
    obtain ⟨-, -, -, -, -, -, hc⟩ :=
      word_b_first D hf htgt hM hA hp hq1 hrun1 hkmb hkb hmb hrun2 hkmc hkc hmc hL
    refine cslot_then_run_dies D hf hn hn3 htgt hM hA
      (x₀ := p * f + (f ^ 2 - 1) + q * f + f ^ 2) (by linarith) hr hfit hrun3 (i := jc) ?_
    rcases hc with ⟨hjc, l, -, hl⟩ | ⟨hjc, l, -, hl⟩
    · left
      refine ⟨by rw [hjc]; congr 3; ring, l, ?_⟩
      unfold FillerAtB
      rw [show p * f + (f ^ 2 - 1) + q * f + f ^ 2 - f ^ 2 - f = p * f + (f ^ 2 - 1) + q * f - f
        by ring]
      exact hl
    · right
      refine ⟨by rw [hjc]; congr 3; ring, l, ?_⟩
      rw [show p * f + (f ^ 2 - 1) + q * f + f ^ 2 - f ^ 2 = p * f + (f ^ 2 - 1) + q * f by ring]
      exact hl

theorem word_c_first_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {p q r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hpqr : p + q + r = n)
    (hrun1 : LaysARun D f 0 p)
    {jc : Fin N} {kc mc : Fin 3} (hkmc : kc ≠ mc)
    (hkc : (D.tile jc).pts kc = mkPt (p * f) 0)
    (hmc : (D.tile jc).pts mc = mkPt (p * f + f ^ 2) 0)
    (hrun2 : LaysARun D f (p * f + f ^ 2) q)
    {jb : Fin N} {kb mb : Fin 3} (hkmb : kb ≠ mb)
    (hkb : (D.tile jb).pts kb = mkPt (p * f + f ^ 2 + q * f) 0)
    (hmb : (D.tile jb).pts mb = mkPt (p * f + f ^ 2 + q * f + (f ^ 2 - 1)) 0)
    (hrun3 : LaysARun D f (p * f + f ^ 2 + q * f + (f ^ 2 - 1)) r) : False := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hc0 : (0:ℝ) < f ^ 2 := by positivity
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (0:ℝ) ≤ q := by positivity
  have hpf : f ≤ p * f := by nlinarith
  have hqf : 0 ≤ (q:ℝ) * f := by positivity
  have hrf : f ≤ r * f := by nlinarith
  have hsum : (p:ℝ) + q + r = f := by rw [← hn]; exact_mod_cast hpqr
  have hL' := baseLen_one f
  have hfit : p * f + f ^ 2 + q * f + (f ^ 2 - 1) + r * f = baseLen 1 f := by
    rw [hL']; linear_combination f * hsum
  
  have fillerB : ∀ {l : Fin N},
      (Set.range (D.tile l).pts = Set.range (flushFiller (p * f - f) f hf1).pts ∨
       Set.range (D.tile l).pts = Set.range (offsetFiller (p * f - f) f hf1).pts) →
      FillerAtB D f (p * f + f ^ 2) hf1 l := by
    intro l hl
    unfold FillerAtB
    rw [show p * f + f ^ 2 - f ^ 2 - f = p * f - f by ring]
    exact hl
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · 
    subst hq0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hkb hmb hrun3 hfit
    obtain ⟨-, ⟨i1, hi1⟩, -⟩ := first_run D hf htgt hM hA hp (by linarith) hrun1
    have hi1' : Set.range (D.tile i1).pts = Set.range (aTileBG (p * f - f) f hf1).pts := hi1
    rcases junction_a_c D hf htgt hM hA (x₀ := p * f) (by linarith) (by linarith) hi1' hkmc hkc hmc
      with ⟨hjc, l, -, -, -, -, hl⟩ | ⟨hjc, l, -, -, -, -, hl⟩
    · 
      have hjc' : Set.range (D.tile jc).pts
          = Set.range (cSlotTile (p * f + f ^ 2 - f ^ 2) f hf1).pts := by
        rw [hjc]; congr 3; ring
      rcases junction_c_b D hf htgt hM hA (x₀ := p * f + f ^ 2) (by linarith) (by linarith) hjc'
        hkmb hkb hmb with ⟨-, l', -, -, -, -, hcap | hover⟩ | ⟨hjb, -⟩
      · exact bCapM_dies D hf (p * f + f ^ 2) hcap (fillerB hl)
      · exact bOverM_dies D hf hn hn3 htgt hM (by linarith) (by linarith) hjc' hover (fillerB hl)
      · exact bslot'_then_run_dies D hf htgt hM hA (Y := p * f + f ^ 2) (by linarith) hr hfit
          hrun3 hjb
    · 
      have hjc' : Set.range (D.tile jc).pts
          = Set.range (cSlotTile' (p * f + f ^ 2 - f ^ 2) f hf1).pts := by
        rw [hjc]; congr 3; ring
      rcases junction_c'_b D hf htgt hM hA (x₀ := p * f + f ^ 2) (by linarith) (by linarith) hjc'
        hkmb hkb hmb with ⟨-, l', -, -, -, -, hl'⟩ | ⟨hjb, -⟩
      · exact cslot'_gb_dies D hf hn hn3 htgt hM (X := p * f) hpf (by linarith) hjc hl hl'
      · exact bslot'_then_run_dies D hf htgt hM hA (Y := p * f + f ^ 2) (by linarith) hr hfit
          hrun3 hjb
  · 
    obtain ⟨ja, ka, ma, hkma, hka, hma⟩ := run_first D hq1 hrun2
    have hL : p * f + f ^ 2 + f ≤ baseLen 1 f := by nlinarith
    obtain ⟨-, hbig⟩ := word_c_first D hf htgt hM hA hp hrun1 hkmc hkc hmc hkma hka hma hL
    have hjc_c : Set.range (D.tile jc).pts = Set.range (cSlotTile (p * f) f hf1).pts →
        Set.range (D.tile jc).pts = Set.range (cSlotTile (p * f + f ^ 2 - f ^ 2) f hf1).pts := by
      intro h; rw [h]; congr 3; ring
    rcases hbig with ⟨hjc, ⟨l, -, hl⟩, hca⟩ | ⟨hjc, ⟨l, -, hl⟩, hca⟩
    · rcases hca with ⟨-, l', -, hcap | hover⟩ | ⟨hja, -⟩
      · exact bCapM_dies D hf (p * f + f ^ 2) hcap (fillerB hl)
      · exact bOverM_dies D hf hn hn3 htgt hM (by linarith) (by linarith) (hjc_c hjc) hover
          (fillerB hl)
      · exact bg_then_b_then_run_dies D hf htgt hM hA (x₀ := p * f + f ^ 2) (by linarith) hq1
          hrun2 ⟨ja, hja⟩ hkmb hkb hmb hr hfit hrun3
    · rcases hca with ⟨-, l', -, hl'⟩ | ⟨hja, -⟩
      · exact cslot'_gb_dies D hf hn hn3 htgt hM (X := p * f) hpf (by linarith) hjc hl hl'
      · exact bg_then_b_then_run_dies D hf htgt hM hA (x₀ := p * f + f ^ 2) (by linarith) hq1
          hrun2 ⟨ja, hja⟩ hkmb hkb hmb hr hfit hrun3

def LaysWordBFirst {N : ℕ} (D : CongruentDissection N) (f : ℝ) (p q r : ℕ) : Prop :=
  LaysARun D f 0 p ∧
  (∃ (jb : Fin N) (kb mb : Fin 3), kb ≠ mb ∧ (D.tile jb).pts kb = mkPt (p * f) 0 ∧
    (D.tile jb).pts mb = mkPt (p * f + (f ^ 2 - 1)) 0) ∧
  LaysARun D f (p * f + (f ^ 2 - 1)) q ∧
  (∃ (jc : Fin N) (kc mc : Fin 3), kc ≠ mc ∧
    (D.tile jc).pts kc = mkPt (p * f + (f ^ 2 - 1) + q * f) 0 ∧
    (D.tile jc).pts mc = mkPt (p * f + (f ^ 2 - 1) + q * f + f ^ 2) 0) ∧
  LaysARun D f (p * f + (f ^ 2 - 1) + q * f + f ^ 2) r

def LaysWordCFirst {N : ℕ} (D : CongruentDissection N) (f : ℝ) (p q r : ℕ) : Prop :=
  LaysARun D f 0 p ∧
  (∃ (jc : Fin N) (kc mc : Fin 3), kc ≠ mc ∧ (D.tile jc).pts kc = mkPt (p * f) 0 ∧
    (D.tile jc).pts mc = mkPt (p * f + f ^ 2) 0) ∧
  LaysARun D f (p * f + f ^ 2) q ∧
  (∃ (jb : Fin N) (kb mb : Fin 3), kb ≠ mb ∧
    (D.tile jb).pts kb = mkPt (p * f + f ^ 2 + q * f) 0 ∧
    (D.tile jb).pts mb = mkPt (p * f + f ^ 2 + q * f + (f ^ 2 - 1)) 0) ∧
  LaysARun D f (p * f + f ^ 2 + q * f + (f ^ 2 - 1)) r

theorem base_word_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {p q r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hpqr : p + q + r = n)
    (hw : LaysWordBFirst D f p q r ∨ LaysWordCFirst D f p q r) : False := by
  rcases hw with ⟨h1, ⟨jb, kb, mb, hkmb, hkb, hmb⟩, h2, ⟨jc, kc, mc, hkmc, hkc, hmc⟩, h3⟩ |
    ⟨h1, ⟨jc, kc, mc, hkmc, hkc, hmc⟩, h2, ⟨jb, kb, mb, hkmb, hkb, hmb⟩, h3⟩
  · exact word_b_first_dies D hf hn hn3 htgt hM hA hp hr hpqr h1 hkmb hkb hmb h2 hkmc hkc hmc h3
  · exact word_c_first_dies D hf hn hn3 htgt hM hA hp hr hpqr h1 hkmc hkc hmc h2 hkmb hkb hmb h3

theorem angleData_f4 : ∃ α β γ : ℝ, AngleData α β γ := by
  refine ⟨modelAlpha 1 4, modelBeta 1 4, 2 * modelAlpha 1 4 + modelBeta 1 4,
    ⟨modelAlpha_pos (by norm_num),
      (modelAlpha_pos (by norm_num)).trans (modelAlpha_lt_modelBeta (by norm_num)),
      (modelAlpha_lt_modelBeta (by norm_num)).ne, rfl,
      modelAngle_rel 1 4, ?_⟩⟩
  have h := modelAlpha_irrational 4 (by norm_num)
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at h
  exact h

theorem word_b_first_hyps_f4' :
    ((4 : ℕ) : ℝ) = 4 ∧ 3 ≤ (4 : ℕ) ∧ 1 + 2 + 1 = (4 : ℕ) ∧
    (1 : ℝ) * 4 = 4 ∧ (1 : ℝ) * 4 + (4 ^ 2 - 1) = 19 ∧
    (1 : ℝ) * 4 + (4 ^ 2 - 1) + 2 * 4 = 27 ∧
    (1 : ℝ) * 4 + (4 ^ 2 - 1) + 2 * 4 + 4 ^ 2 = 43 ∧
    (1 : ℝ) * 4 + (4 ^ 2 - 1) + 2 * 4 + 4 ^ 2 + 1 * 4 = baseLen 1 4 ∧
    ∃ α β γ, AngleData α β γ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [baseLen_one]; norm_num, angleData_f4⟩

theorem word_c_first_hyps_f4 :
    ((4 : ℕ) : ℝ) = 4 ∧ 3 ≤ (4 : ℕ) ∧ 1 + 1 + 2 = (4 : ℕ) ∧
    (1 : ℝ) * 4 = 4 ∧ (1 : ℝ) * 4 + 4 ^ 2 = 20 ∧ (1 : ℝ) * 4 + 4 ^ 2 + 1 * 4 = 24 ∧
    (1 : ℝ) * 4 + 4 ^ 2 + 1 * 4 + (4 ^ 2 - 1) = 39 ∧
    (1 : ℝ) * 4 + 4 ^ 2 + 1 * 4 + (4 ^ 2 - 1) + 2 * 4 = baseLen 1 4 ∧
    ∃ α β γ, AngleData α β γ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [baseLen_one]; norm_num, angleData_f4⟩

theorem reflX_f4 : reflX 47 (mkPt 4 0) = mkPt 43 0 ∧ reflX 47 (mkPt 20 0) = mkPt 27 0 := by
  refine ⟨?_, ?_⟩ <;> rw [reflX_apply] <;> norm_num

theorem det_modelTri {f : ℝ} (hf : 1 < f) :
    det3 (f ^ 2) 0 0 0 (dBG f / f) (1 / f * apexH f) ≠ 0 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have : det3 (f ^ 2) 0 0 0 (dBG f / f) (1 / f * apexH f) = -(f * apexH f) := by
    unfold det3; field_simp; ring
  rw [this]; exact neg_ne_zero.mpr (mul_pos (by linarith) (apexH_pos hf)).ne'

noncomputable def modelTri (f : ℝ) (hf : 1 < f) : Tri :=
  mkTri (f ^ 2) 0 0 0 (dBG f / f) (1 / f * apexH f) (det_modelTri hf)

open Erdos634.TilePlacement in
theorem modelTri_sides {f : ℝ} (hf : 2 ≤ f) :
    sideOpp (modelTri f (by linarith)) 0 = f ∧
    sideOpp (modelTri f (by linarith)) 1 = f ^ 2 - 1 ∧
    sideOpp (modelTri f (by linarith)) 2 = f ^ 2 := by
  have hf1 : 1 < f := by linarith
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : (0:ℝ) ≤ f ^ 2 - 1 := by nlinarith
  simp only [sideOpp, modelTri, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂]
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt 0 0) (mkPt (dBG f / f) (1 / f * apexH f)) = f
    refine dist_eq_of_sq_eq ?_ dist_nonneg (by linarith)
    rw [dist_sq_zero_kapex hf1]; unfold h2 dBG; field_simp; ring
  · show dist (mkPt (dBG f / f) (1 / f * apexH f)) (mkPt (f ^ 2) 0) = f ^ 2 - 1
    refine dist_eq_of_sq_eq ?_ dist_nonneg hb
    rw [dist_comm, dist_sq_zero_kapex hf1]; unfold h2 dBG; field_simp; ring
  · show dist (mkPt (f ^ 2) 0) (mkPt 0 0) = f ^ 2
    refine dist_eq_of_sq_eq ?_ dist_nonneg (by positivity)
    rw [dist_sq_mkPt]; ring

theorem cornerAngle_eq_of_cos {p q r : Plane} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (h : Real.cos (cornerAngle p q r) = Real.cos θ) : cornerAngle p q r = θ :=
  Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨hθ0, hθπ⟩ h

theorem modelTri_angles {f : ℝ} (hf : 2 ≤ f) :
    cornerAngle ((modelTri f (by linarith)).pts 1) ((modelTri f (by linarith)).pts 0)
        ((modelTri f (by linarith)).pts 2) = modelAlpha 1 f ∧
    cornerAngle ((modelTri f (by linarith)).pts 2) ((modelTri f (by linarith)).pts 1)
        ((modelTri f (by linarith)).pts 0) = modelBeta 1 f ∧
    cornerAngle ((modelTri f (by linarith)).pts 0) ((modelTri f (by linarith)).pts 2)
        ((modelTri f (by linarith)).pts 1) = 2 * modelAlpha 1 f + modelBeta 1 f := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  obtain ⟨hs0, hs1, hs2⟩ := modelTri_sides hf
  simp only [Erdos634.TilePlacement.sideOpp] at hs0 hs1 hs2
  have hs0' : dist ((modelTri f hf1).pts 1) ((modelTri f hf1).pts 2) = f := hs0
  have hs1' : dist ((modelTri f hf1).pts 2) ((modelTri f hf1).pts 0) = f ^ 2 - 1 := hs1
  have hs2' : dist ((modelTri f hf1).pts 0) ((modelTri f hf1).pts 1) = f ^ 2 := hs2
  have hα0 := modelAlpha_pos hf1
  have hαπ := modelAlpha_lt_pi_div_three hf1
  have hβ := modelBeta_mem one_pos hf1
  have hpi := Real.pi_pos
  have hcosα := cos_modelAlpha one_pos hf1
  have hcosβ := cos_modelBeta one_pos hf1
  have hrel := modelAngle_rel 1 f
  
  have hA : cornerAngle ((modelTri f hf1).pts 1) ((modelTri f hf1).pts 0) ((modelTri f hf1).pts 2)
      = modelAlpha 1 f := by
    refine cornerAngle_eq_of_cos hα0.le (by linarith) ?_
    have hlc := EuclideanGeometry.law_cos ((modelTri f hf1).pts 1) ((modelTri f hf1).pts 0)
      ((modelTri f hf1).pts 2)
    unfold cornerAngle
    rw [hs0', dist_comm ((modelTri f hf1).pts 1), hs2', hs1'] at hlc
    rw [hcosα]
    have hne : 2 * f ^ 2 * (f ^ 2 - 1) ≠ 0 := by positivity
    field_simp
    nlinarith [hlc]
  
  have hB : cornerAngle ((modelTri f hf1).pts 2) ((modelTri f hf1).pts 1) ((modelTri f hf1).pts 0)
      = modelBeta 1 f := by
    refine cornerAngle_eq_of_cos hβ.1.le (by linarith) ?_
    have hlc := EuclideanGeometry.law_cos ((modelTri f hf1).pts 2) ((modelTri f hf1).pts 1)
      ((modelTri f hf1).pts 0)
    unfold cornerAngle
    rw [hs1', dist_comm ((modelTri f hf1).pts 2), hs0', hs2'] at hlc
    rw [hcosβ, baseLen_one]
    have hne : 2 * f * f ^ 2 ≠ 0 := by positivity
    field_simp
    nlinarith [hlc]
  refine ⟨hA, hB, ?_⟩
  have hsum := cornerAngle_sum (modelTri f hf1)
  rw [hA, hB] at hsum
  linarith

theorem bundle_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ (T : Tri) (α β γ : ℝ),
      Erdos634.TilePlacement.sideOpp T 0 = n ∧ Erdos634.TilePlacement.sideOpp T 1 = (n : ℝ) ^ 2 - 1 ∧
      Erdos634.TilePlacement.sideOpp T 2 = (n : ℝ) ^ 2 ∧
      cornerAngle (T.pts 1) (T.pts 0) (T.pts 2) = α ∧
      cornerAngle (T.pts 2) (T.pts 1) (T.pts 0) = β ∧
      cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = γ ∧ AngleData α β γ ∧
      ∀ {N : ℕ} (D : CongruentDissection N), D.model = T → ModelData D n α β γ := by
  have hf : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hf1 : (1:ℝ) < n := by linarith
  obtain ⟨hs0, hs1, hs2⟩ := modelTri_sides hf
  obtain ⟨hA, hB, hC⟩ := modelTri_angles hf
  refine ⟨modelTri n hf1, modelAlpha 1 n, modelBeta 1 n, 2 * modelAlpha 1 n + modelBeta 1 n,
    hs0, hs1, hs2, hA, hB, hC,
    ⟨modelAlpha_pos hf1, (modelAlpha_pos hf1).trans (modelAlpha_lt_modelBeta hf),
      (modelAlpha_lt_modelBeta hf).ne, rfl, modelAngle_rel 1 n,
      modelAlpha_irrational n hn⟩, ?_⟩
  intro N D hD
  exact ⟨by rw [hD]; exact hs0, by rw [hD]; exact hs1, by rw [hD]; exact hs2,
    by rw [hD]; exact hA, by rw [hD]; exact hB, by rw [hD]; exact hC⟩

end Erdos634.MarchCompose
end PackMod_39_02

section PackMod_39_03
open scoped Classical
open Erdos634.RouteOneCrossing (selfDissection)
open Erdos634.Geometry Erdos634.BaseBetaTargetCoord Erdos634.CertCoord Erdos634.Draft.RWPieces

namespace Erdos634.Draft.RWEast

theorem dist_bigTri (A B C : Plane) (h : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k)
    (i j : Fin 3) :
    dist ((Erdos634.Subdivision.bigTri A B C h k hk).pts i) ((Erdos634.Subdivision.bigTri A B C h k hk).pts j)
      = (k : ℝ) * dist (![A, B, C] i) (![A, B, C] j) := by
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  have hpts : ∀ y : Fin 3, (Erdos634.Subdivision.bigTri A B C h k hk).pts y
      = Erdos634.Subdivision.bigMap A (k : ℝ) (![A, B, C] y) := by
    intro y
    rcases htri y with rfl | rfl | rfl <;>
      simp [Erdos634.Subdivision.bigTri, Erdos634.Subdivision.bigMap, Erdos634.Subdivision.P,
        AffineMap.homothety_apply, add_comm]
  have key : ∀ p q : Plane, dist (Erdos634.Subdivision.bigMap A (k : ℝ) p)
      (Erdos634.Subdivision.bigMap A (k : ℝ) q) = (k : ℝ) * dist p q := by
    intro p q
    simp only [Erdos634.Subdivision.bigMap, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    rw [dist_eq_norm, dist_eq_norm, show (k : ℝ) • (p - A) + A - ((k : ℝ) • (q - A) + A)
      = (k : ℝ) • (p - q) by module, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk']
  rw [hpts i, hpts j]; exact key _ _

theorem tri_eta (T : Tri) :
    ∃ h : AffineIndependent ℝ ![T.pts 0, T.pts 1, T.pts 2], T = ⟨![T.pts 0, T.pts 1, T.pts 2], h⟩ := by
  have hfun : (![T.pts 0, T.pts 1, T.pts 2] : Fin 3 → Plane) = T.pts := by
    funext k; fin_cases k <;> rfl
  refine ⟨hfun ▸ T.indep, ?_⟩
  obtain ⟨p, i⟩ := T
  congr
  funext k; fin_cases k <;> rfl

theorem east_dissection (e f : ℝ) (fN : ℕ) (hfN : (fN : ℝ) = f) (hfpos : 0 < fN)
    (he : 0 < e) (hef : e < f) (M : Tri)
    (hM0 : M.oppLen 0 = e * f) (hM1 : M.oppLen 1 = f ^ 2 - e ^ 2) (hM2 : M.oppLen 2 = f ^ 2) :
    ∃ E : CongruentDissection (fN * fN * 1), E.target.Congruent (eTri he hef) ∧ E.model = M := by
  set M2 : Tri := M.relabel (Equiv.swap (1 : Fin 3) 2) with hM2def
  have hp0 : M2.pts 0 = M.pts 0 := by simp [hM2def, Tri.relabel_pts, Equiv.swap_apply_of_ne_of_ne]
  have hp1 : M2.pts 1 = M.pts 2 := by simp [hM2def, Tri.relabel_pts]
  have hp2 : M2.pts 2 = M.pts 1 := by simp [hM2def, Tri.relabel_pts]
  obtain ⟨hind, heta⟩ := tri_eta M2
  set D0 : CongruentDissection 1 :=
    { toDissection := selfDissection M2
      model := M
      tiles_congruent := fun _ => (M.congruent_relabel (Equiv.swap (1 : Fin 3) 2)).symm } with hD0
  obtain ⟨E, hEt, hEm⟩ := Erdos634.Ladder.ladder (M2.pts 0) (M2.pts 1) (M2.pts 2) hind D0
    (heta) fN hfpos
  refine ⟨E, ?_, hEm⟩
  rw [hEt]
  have hd := dist_bigTri (M2.pts 0) (M2.pts 1) (M2.pts 2) hind fN hfpos
  have o0 : dist (M.pts 1) (M.pts 2) = e * f := hM0
  have o1 : dist (M.pts 2) (M.pts 0) = f ^ 2 - e ^ 2 := hM1
  have o2 : dist (M.pts 0) (M.pts 1) = f ^ 2 := hM2
  refine SssCongruent.congruent_of_dist_three ?_ ?_ ?_
  · rw [hd 0 1]
    show (fN : ℝ) * dist (M2.pts 0) (M2.pts 1) = dist ((eTri he hef).pts 0) ((eTri he hef).pts 1)
    rw [hp0, hp1, dist_comm, o1, hfN]
    show f * (f ^ 2 - e ^ 2) = dist (mkPt (baseLen e f / 2) (height e f)) (mkPt (xP e f) 0)
    rw [d_AP he hef]
  · rw [hd 1 2]
    show (fN : ℝ) * dist (M2.pts 1) (M2.pts 2) = dist ((eTri he hef).pts 1) ((eTri he hef).pts 2)
    rw [hp1, hp2, dist_comm, o0, hfN]
    show f * (e * f) = dist (mkPt (xP e f) 0) (mkPt (baseLen e f) 0)
    rw [d_PE he hef]; ring
  · rw [hd 2 0]
    show (fN : ℝ) * dist (M2.pts 2) (M2.pts 0) = dist ((eTri he hef).pts 2) ((eTri he hef).pts 0)
    rw [hp2, hp0, dist_comm, o2, hfN]
    show f * f ^ 2 = dist (mkPt (baseLen e f) 0) (mkPt (baseLen e f / 2) (height e f))
    rw [dist_comm, d_AE he hef]; ring

end Erdos634.Draft.RWEast
end PackMod_39_03

section PackMod_39_04
namespace Erdos634.Geometry.CaseA.LemmaH

open Polynomial IntermediateField

theorem I_isIntegral : IsIntegral ℚ Complex.I := by
  refine ⟨X ^ 2 + 1, by monicity!, ?_⟩
  simp

theorem finrank_QI_le : Module.finrank ℚ QI ≤ 2 := by
  rw [adjoin.finrank I_isIntegral]
  have h := minpoly.degree_le_of_ne_zero ℚ Complex.I (p := X ^ 2 + 1)
    (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this) (by simp)
  rw [show (X ^ 2 + 1 : ℚ[X]) = X ^ 2 + C 1 by simp, degree_X_pow_add_C (by norm_num)] at h
  exact natDegree_le_of_degree_le h

theorem totient_le_two_mul_deg {ω : ℂ} {M : ℕ} (hω : IsPrimitiveRoot ω M) (hM : 0 < M) :
    M.totient ≤ 2 * (minpoly QI ω).natDegree := by
  have hωZ : IsIntegral ℚ ω := (hω.isIntegral hM).tower_top
  have hωQ : IsIntegral QI ω := hωZ.tower_top
  haveI : FiniteDimensional ℚ QI := adjoin.finiteDimensional I_isIntegral
  set E : IntermediateField QI ℂ := QI⟮ω⟯
  haveI : FiniteDimensional QI E := adjoin.finiteDimensional hωQ
  haveI : FiniteDimensional ℚ E := Module.Finite.trans QI E
  have htower := Module.finrank_mul_finrank ℚ QI E
  have hE : Module.finrank QI E = (minpoly QI ω).natDegree := adjoin.finrank hωQ
  set x : E := ⟨ω, mem_adjoin_simple_self QI ω⟩
  have hx : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ E := minpoly.natDegree_le x
  have hmx : minpoly ℚ x = minpoly ℚ ω := by
    rw [← minpoly.algebraMap_eq (algebraMap E ℂ).injective x]; rfl
  have hdeg : (minpoly ℚ ω).natDegree = M.totient := by
    rw [← cyclotomic_eq_minpoly_rat hω hM, natDegree_cyclotomic]
  rw [hmx, hdeg] at hx
  have h2 := finrank_QI_le
  rw [← htower, hE] at hx
  calc M.totient ≤ Module.finrank ℚ QI * (minpoly QI ω).natDegree := hx
    _ ≤ 2 * (minpoly QI ω).natDegree := Nat.mul_le_mul_right _ h2

theorem indep_of_totient {ω : ℂ} {M : ℕ} (hω : IsPrimitiveRoot ω M) (hM : 0 < M)
    (h10 : 10 ≤ M.totient) :
    LinearIndependent QI (fun k : Fin 5 => ω ^ (k : ℕ)) := by
  have hd := totient_le_two_mul_deg hω hM
  have h5 : 5 ≤ (minpoly QI ω).natDegree := by omega
  exact (linearIndependent_pow (K := QI) ω).comp (Fin.castLE h5) (Fin.castLE_injective h5)

theorem indep_of_scaled {ζ ω : ℂ} (u : QI) (hu : u ≠ 0) (hω : (u : ℂ) * ζ = ω)
    (h : LinearIndependent QI (fun k : Fin 5 => ω ^ (k : ℕ))) :
    LinearIndependent QI (fun k : Fin 5 => ζ ^ (k : ℕ)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg k
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have := h (fun k => g k * u⁻¹ ^ (k : ℕ)) (by
    rw [← hg]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [IntermediateField.smul_def, smul_eq_mul]
    rw [← hω]
    push_cast
    have e1 : (u : ℂ)⁻¹ ^ (k : ℕ) * ((u : ℂ) * ζ) ^ (k : ℕ) = ζ ^ (k : ℕ) := by
      rw [← mul_pow]; congr 1; field_simp
    rw [mul_assoc, e1]) k
  simpa [hu] using this

theorem hcore_of_primitive {θ : ℝ} (u : QI) (hu : u ≠ 0) {M : ℕ} (hM : 0 < M)
    (hω : IsPrimitiveRoot ((u : ℂ) * Complex.exp (θ * Complex.I)) M) (h10 : 10 ≤ M.totient) :
    HCore θ :=
  generic_kill (indep_of_scaled u hu rfl (indep_of_totient hω hM h10))

end Erdos634.Geometry.CaseA.LemmaH
end PackMod_39_04

