import Mathlib

open Filter Topology

-- ψ = Γ'/Γ (note.tex, "Write $\psi=\Gamma'/\Gamma$")
noncomputable def yczPsi (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

-- R(x) = ψ(x+1/2) - log x  (note.tex, eq:R)
noncomputable def yczR (x : ℝ) : ℝ := yczPsi (x + 1 / 2) - Real.log x

-- Complete monotonicity on (0,∞): smoothness and (-1)^n f^{(n)}(x) ≥ 0 for all n ≥ 0, x > 0
def yczCompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioi 0) ∧
    ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n f (Set.Ioi 0) x

-- The polynomial--R form of Problem 1 (note.tex, eq:problem):
-- F(x) = R(x) ∑_{k=0}^{n+1} a_k x^{2k} - ∑_{k=0}^{n} b_k x^{2k}
noncomputable def yczF (n : ℕ) (a : Fin (n + 2) → ℝ) (b : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  yczR x * (∑ k : Fin (n + 2), a k * x ^ (2 * (k : ℕ))) -
    ∑ k : Fin (n + 1), b k * x ^ (2 * (k : ℕ))

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 2) → ℝ) (b : Fin (n + 1) → ℝ),
    -- every solution of Problem 1 has a_0 > 0
    ((yczCompletelyMonotone (yczF n a b) ∧
        ∃ c : ℝ, c ≠ 0 ∧
          Tendsto (fun x : ℝ => x ^ (2 * n + 4) * yczF n a b x) atTop (𝓝 c)) →
      0 < a 0) ∧
    -- a nonconstant completely monotone function of this form has a_0 > 0
    ((yczCompletelyMonotone (yczF n a b) ∧
        ∃ x : ℝ, 0 < x ∧ ∃ y : ℝ, 0 < y ∧ yczF n a b x ≠ yczF n a b y) →
      0 < a 0)
