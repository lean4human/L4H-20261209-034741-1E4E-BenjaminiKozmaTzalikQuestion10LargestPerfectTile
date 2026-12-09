import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Set.Card

/-- A tile gives each lattice point exactly one containing translate. -/
def BKTPerfectTile.Tiles {d : ℕ} (A : Set (Fin d → ℤ)) : Prop :=
  ∃ T : Set (Fin d → ℤ), ∀ x : Fin d → ℤ, ∃! t, t ∈ T ∧ x - t ∈ A

/-- Every nonempty subset of a perfect set tiles the whole lattice. -/
def BKTPerfectTile.Perfect {d : ℕ} (S : Set (Fin d → ℤ)) : Prop :=
  ∀ A : Set (Fin d → ℤ), A ⊆ S → A.Nonempty → BKTPerfectTile.Tiles A

/-- An exact answer is a common upper bound attained by a perfect set. -/
def BKTPerfectTile.IsLargestSize (d : ℕ) (m : ℕ∞) : Prop :=
  (∀ S : Set (Fin d → ℤ), BKTPerfectTile.Perfect S → S.encard ≤ m) ∧
    ∃ S : Set (Fin d → ℤ), BKTPerfectTile.Perfect S ∧ S.encard = m

/-- Benjamini–Kozma–Tzalik, arXiv:2303.07956v2, Question 10, page 6. -/
def wishpool_target_prop : Prop :=
  ∃ answer : ℕ → ℕ∞, ∀ d : ℕ, 2 ≤ d → BKTPerfectTile.IsLargestSize d (answer d)
