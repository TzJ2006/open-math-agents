import OMAStatements.S_mo_207215
import Mathlib

open OMA.S_mo_207215 in
theorem OMA.solution : type_of% @OMA.S_mo_207215.main := by
  intro d Λ p c C hp hsum hc hC hcov f S T a b
  have bnd : ∀ (S' : Finset Λ) x, low S' f ≤ block S' f x ∧ block S' f x ≤ high S' f := fun S' x =>
    ⟨Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => by by_cases h : x i <;> simp [bit, h]),
     Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => by by_cases h : x i <;> simp [bit, h])⟩
  have gen : ∀ u v : ℝ, (∀ x, 0 ≤ (block S f x - u) * (block T f x - v)) →
      a * b - (a - u) * (b - v) ≤ mean p (block Finset.univ f) := by
    intro u v h
    have e : ∀ x, block Finset.univ f x = block S f x * block T f x := fun x => by
      rw [block, block, block, ← Real.exp_add, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    have h2 : ∑ x, p x * ((block S f x - u) * (block T f x - v)) =
        mean p (block Finset.univ f) - v * a - u * b + u * v * ∑ x, p x := by
      simp only [mean, e, a, b, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsum] at h2
    nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => mul_nonneg (hp x) (h x)]
  rw [sub_le_comm]
  exact le_min (by linarith [gen _ _ fun x => mul_nonneg (sub_nonneg.2 (bnd S x).1) (sub_nonneg.2 (bnd T x).1)])
    (by linarith [gen _ _ fun x => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (bnd S x).2) (sub_nonpos.2 (bnd T x).2)])
