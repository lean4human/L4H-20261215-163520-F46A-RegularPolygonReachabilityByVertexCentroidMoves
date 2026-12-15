import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

abbrev ToppPolygon (n : ℕ) := Fin n → ℝ × ℝ

noncomputable def toppVertexCentroid {n : ℕ} (P : ToppPolygon n) : ℝ × ℝ :=
  ((∑ i, (P i).1) / (n : ℝ), (∑ i, (P i).2) / (n : ℝ))

def toppCentroidMove {n : ℕ} (permissive : Bool) (P Q : ToppPolygon n) : Prop :=
  ∃ i : Fin n, (∀ j, j ≠ i → Q j = P j) ∧
    ((∃ t : ℝ, Q i = P i + t • (toppVertexCentroid P - P i)) ∨
      (permissive = true ∧ P i = toppVertexCentroid P))

def toppNoncollinear {n : ℕ} (P : ToppPolygon n) : Prop :=
  ∃ i j k : Fin n,
    ((P j).1 - (P i).1) * ((P k).2 - (P i).2) ≠
    ((P j).2 - (P i).2) * ((P k).1 - (P i).1)

def toppRegularPolygon {n : ℕ} (P : ToppPolygon n) : Prop :=
  ∃ a b r θ s : ℝ, 0 < r ∧ (s = 1 ∨ s = -1) ∧
    ∀ i : Fin n, P i =
      (a + r * Real.cos (θ + s * 2 * Real.pi * (i.val : ℝ) / (n : ℝ)),
       b + r * Real.sin (θ + s * 2 * Real.pi * (i.val : ℝ) / (n : ℝ)))

def toppRegularizable {n : ℕ} (permissive : Bool) (P : ToppPolygon n) : Prop :=
  ∃ (m : ℕ) (F : ℕ → ToppPolygon n), F 0 = P ∧ toppRegularPolygon (F m) ∧
    ∀ k < m, toppCentroidMove permissive (F k) (F (k + 1))

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ P : ToppPolygon n,
    (toppRegularizable false P ↔ toppNoncollinear P) ∧ toppRegularizable true P
