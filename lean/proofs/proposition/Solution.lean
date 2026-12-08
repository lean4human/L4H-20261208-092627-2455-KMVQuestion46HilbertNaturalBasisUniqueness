-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.HilbertNaturalBasisNonuniqueness

open scoped lp
open D5.S3.QuadraticForms.EvolutionAlgebras.HilbertNaturalBasisNonuniqueness

private theorem multiplication_formula (x y : lp (fun _ : ℕ+ => ℂ) 2) :
    mu x y = ∑' i : ℕ+, (x i * y i) • e (if i = 1 then 1 else i - 1) := rfl

private theorem basis_coordinate (i : ℕ+) :
    e i = (lp.single 2 i 1 : lp (fun _ : ℕ+ => ℂ) 2) := by
  apply e.repr.injective
  rw [e.repr_self]
  rfl

private theorem square_table (i j : ℕ+) :
    mu (e i) (e j) = if i = j then e (if i = 1 then 1 else i - 1) else 0 := by
  rw [multiplication_formula]
  simp_rw [basis_coordinate]
  rw [tsum_eq_single i]
  · simp [lp.single_apply, Pi.single_apply]
  · intro k hk
    simp [lp.single_apply, Pi.single_apply, hk.symm]

private theorem second_basis_formula (i : ℕ+) :
    f i =
      if i = 1 then (3 / 5 : ℂ) • e 1 + (4 / 5 : ℂ) • e 2
      else if i = 2 then (-4 / 5 : ℂ) • e 1 + (3 / 5 : ℂ) • e 2
      else e i := by
  unfold f
  rw [HilbertBasis.coe_mk]
  rfl

private theorem second_basis_natural (i j : ℕ+) (hij : i ≠ j) :
    mu (f i) (f j) = 0 := by
  simp only [second_basis_formula]
  split_ifs <;> subst_vars
  all_goals try simp only [ContinuousLinearMap.map_add₂, ContinuousLinearMap.map_smul₂]
  all_goals try simp only [map_add, map_smul, square_table]
  all_goals norm_num [show (2 : ℕ+) - 1 = 1 by decide] at *
  all_goals simp_all [eq_comm]
  all_goals module

private theorem dense_products :
    (Submodule.span ℂ {z : lp (fun _ : ℕ+ => ℂ) 2 |
      ∃ x y : lp (fun _ : ℕ+ => ℂ) 2, mu x y = z}).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← e.dense_span]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  apply Submodule.subset_span
  refine ⟨e (i + 1), e (i + 1), ?_⟩
  rw [square_table, ite_eq_left rfl, ite_eq_right (ne_of_gt (PNat.lt_add_left 1 i))]
  simp

private theorem first_rotated_vector_not_scalar (j : ℕ+) (c : ℂ) :
    f 1 ≠ c • e j := by
  intro heq
  rw [second_basis_formula, ite_eq_left rfl] at heq
  have h1 := congrArg (fun x : lp (fun _ : ℕ+ => ℂ) 2 => inner ℂ (e 1) x) heq
  have h2 := congrArg (fun x : lp (fun _ : ℕ+ => ℂ) 2 => inner ℂ (e 2) x) heq
  simp only [inner_add_right, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at h1 h2
  by_cases hj : j = 1
  · norm_num [hj] at h2
  · norm_num [hj, eq_comm] at h1

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ+ => ℂ) 2) := by
    apply TopologicalSpace.isSeparable_univ_iff.mp
    have hspan := (Set.countable_range e).isSeparable.span (R := ℂ)
    have hclosure := hspan.closure
    rw [← Submodule.topologicalClosure_coe, e.dense_span] at hclosure
    simpa using hclosure
  have hcomm (x y : lp (fun _ : ℕ+ => ℂ) 2) : mu x y = mu y x := by
    simp only [multiplication_formula, mul_comm (x _) (y _)]
  have hbound (x : lp (fun _ : ℕ+ => ℂ) 2) :
      ∃ M : ℝ, 0 < M ∧ ∀ y, ‖mu x y‖ ≤ M * ‖y‖ := by
    refine ⟨‖mu x‖ + 1, by positivity, fun y => ?_⟩
    exact (mu x).le_opNorm y |>.trans (by gcongr; linarith)
  obtain ⟨σ, c, _, identify⟩ := h.2 _ mu.toLinearMap₁₂ hcomm hbound dense_products ℕ+ ℕ+ e f
    (by intro i j hij; simp [square_table, hij]) second_basis_natural
  exact first_rotated_vector_not_scalar (σ 1) (c 1) (identify 1)
