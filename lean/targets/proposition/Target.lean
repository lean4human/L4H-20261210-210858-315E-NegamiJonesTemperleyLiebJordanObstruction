import Mathlib

open Matrix

/- Path-model definitions from the fixed Trureturing development. -/

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A finite path with both endpoints fixed and every consecutive pair related. -/
def D5.S3.Quantum.Algebra.WeightedLegalPathTemperleyLieb.LegalPath (R : L → L → Prop) (n : ℕ) (s t : L) : Type _ :=
  {x : Fin (n + 1) → L //
    x 0 = s ∧ x (Fin.last n) = t ∧
      ∀ k : Fin n, R (x k.castSucc) (x k.succ)}

open D5.S3.Quantum.Algebra.WeightedLegalPathTemperleyLieb

noncomputable instance D5.S3.Quantum.Algebra.WeightedLegalPathTemperleyLieb.legalPathFintype (R : L → L → Prop) (n : ℕ) (s t : L) :
    Fintype (LegalPath R n s t) := by
  classical
  unfold LegalPath
  infer_instance

/-- The entry in FT.12, with the square root kept in its literal form. -/
noncomputable def D5.S3.Quantum.Algebra.WeightedLegalPathTemperleyLieb.pathProjection (R : L → L → Prop) (d : L → ℝ) (δ : ℝ)
    (n : ℕ) (s t : L) (i : ℕ) (hi : 0 < i ∧ i < n) :
    Matrix (LegalPath R n s t) (LegalPath R n s t) ℂ :=
  fun x y =>
    if (∀ k : Fin (n + 1), k.val ≠ i → x.1 k = y.1 k) ∧
        x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩ then
      ((Real.sqrt (d (x.1 ⟨i, by omega⟩) * d (y.1 ⟨i, by omega⟩)) /
        (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) else 0

def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.adj (ℓ : ℕ) : Fin (ℓ - 1) → Fin (ℓ - 1) → Prop :=
  (SimpleGraph.pathGraph (ℓ - 1)).Adj

open D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction

instance D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.adjDecidable (ℓ : ℕ) : DecidableRel (adj ℓ) := fun a b =>
  decidable_of_iff (a.val + 1 = b.val ∨ b.val + 1 = a.val)
    SimpleGraph.pathGraph_adj.symm

noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.mu (ℓ : ℕ) (a : Fin (ℓ - 1)) : ℝ :=
  Real.sin (((a.val : ℝ) + 1) * Real.pi / ℓ)

noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.delta (ℓ : ℕ) : ℝ := 2 * Real.cos (Real.pi / ℓ)

/-- The first vertex is paper vertex 1. -/
def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.v1 (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : Fin (ℓ - 1) := ⟨0, by omega⟩

abbrev D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.Sector (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) :=
  LegalPath (adj ℓ) (n + 1) (v1 ℓ hℓ) t

noncomputable instance D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.sectorFintype (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) : Fintype (Sector ℓ n hℓ t) :=
  inferInstanceAs (Fintype (LegalPath (adj ℓ) (n + 1) (v1 ℓ hℓ) t))

noncomputable instance D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.sectorDecidableEq (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) : DecidableEq (Sector ℓ n hℓ t) :=
  Classical.decEq _

/-- Generator `j` acts at path vertex `j + 1`; out-of-range indices are zero. -/
noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.E (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) (j : ℕ) :
    Matrix (Sector ℓ n hℓ t) (Sector ℓ n hℓ t) ℂ :=
  if hj : j < n then
    (delta ℓ : ℂ) • pathProjection (adj ℓ) (mu ℓ) (delta ℓ) (n + 1) (v1 ℓ hℓ) t
      (j + 1) ⟨by omega, by omega⟩
  else 0

noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.alpha (ℓ : ℕ) : ℂ :=
  Complex.I * Complex.exp (-((Real.pi : ℂ) * Complex.I) / (2 * (ℓ : ℂ)))

noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.rho (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) (j : ℕ) :
    Matrix (Sector ℓ n hℓ t) (Sector ℓ n hℓ t) ℂ :=
  alpha ℓ • 1 + (alpha ℓ)⁻¹ • E ℓ n hℓ t j

noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.s (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) (i : ℕ) := rho ℓ n hℓ t i

/-- Zero-based seed: `seed j` is the paper's `g (j + 1)`. -/
noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.seed (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) : ℕ →
    Matrix (Sector ℓ n hℓ t) (Sector ℓ n hℓ t) ℂ
  | 0 => rho ℓ n hℓ t 0 * rho ℓ n hℓ t 0
  | j + 1 => s ℓ n hℓ t (j + 1) * seed ℓ n hℓ t j * (s ℓ n hℓ t (j + 1))⁻¹

noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.g (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) (j : Fin n) :=
  seed ℓ n hℓ t j.val

noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.lmBlock {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (U G H : Matrix X X ℂ) : Matrix (Fin n × X) (Fin n × X) ℂ :=
  fun x y =>
    if x.1.val = 0 ∧ y.1.val = 1 then (U * G) x.2 y.2
    else if x.1.val = 1 ∧ y.1.val = 0 then U x.2 y.2
    else if x.1.val = 1 ∧ y.1.val = 1 then (U * (1 - H)) x.2 y.2
    else if 2 ≤ x.1.val ∧ x.1 = y.1 then U x.2 y.2 else 0

/-- Equation (braid-matrices) at `i = 1`, using zero-based slot indices. -/
noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.S1 (ℓ n : ℕ) (hℓ : 2 ≤ ℓ) (t : Fin (ℓ - 1)) :
    Matrix (Fin n × Sector ℓ n hℓ t) (Fin n × Sector ℓ n hℓ t) ℂ := by
  classical
  let U := s ℓ n hℓ t 1
  let G := seed ℓ n hℓ t 0
  let H := seed ℓ n hℓ t 1
  exact lmBlock n U G H

noncomputable def D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction.b (ℓ : ℕ) : ℂ := -(alpha ℓ)⁻¹ ^ 3

def wishpool_target_prop : Prop :=
  ∀ (ℓ n : ℕ) (t : Fin (ℓ - 1))
    (hpair :
      (n = 3 ∧ (ℓ = 4 ∨ ℓ = 5 ∨ ℓ = 6 ∨ ℓ = 7 ∨ ℓ = 8 ∨ ℓ = 10 ∨ ℓ = 12 ∨ ℓ = 16)) ∨
      (n = 4 ∧ (ℓ = 5 ∨ ℓ = 7))),
    let h₂ : 2 ≤ ℓ := by omega
    2 ≤ Fintype.card (Sector ℓ n h₂ t) →
    (∀ (j : Fin n) (v : Sector ℓ n h₂ t → ℂ),
      g ℓ n h₂ t j *ᵥ v = v → v = 0) →
    ∃ z : ℂ, ∃ w : Fin n × Sector ℓ n h₂ t → ℂ,
      (S1 ℓ n h₂ t - z • 1) *ᵥ ((S1 ℓ n h₂ t - z • 1) *ᵥ w) = 0 ∧
      (S1 ℓ n h₂ t - z • 1) *ᵥ w ≠ 0
