import Mathlib.Analysis.InnerProductSpace.l2Space

/-- The basis-uniqueness assertion in Question 46 over one scalar field. -/
def KMVQuestion46Uniqueness (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (m : H →ₗ[𝕜] H →ₗ[𝕜] H),
    (∀ x y, m x y = m y x) →
    (∀ x, ∃ M : ℝ, 0 < M ∧ ∀ y, ‖m x y‖ ≤ M * ‖y‖) →
    (Submodule.span 𝕜 {z : H | ∃ x y : H, m x y = z}).topologicalClosure = ⊤ →
    ∀ (I J : Type) [Countable I] [Countable J]
      (e : HilbertBasis I 𝕜 H) (f : HilbertBasis J 𝕜 H),
      (∀ i j, i ≠ j → m (e i) (e j) = 0) →
      (∀ i j, i ≠ j → m (f i) (f j) = 0) →
      ∃ (σ : J ≃ I) (c : J → 𝕜),
        (∀ j, ‖c j‖ = 1) ∧ ∀ j, f j = c j • e (σ j)

/-- The first sentence of Question 46 for real and complex Hilbert evolution algebras. -/
def wishpool_target_prop : Prop :=
  KMVQuestion46Uniqueness ℝ ∧ KMVQuestion46Uniqueness ℂ
