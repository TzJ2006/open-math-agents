import OMAStatements.S_mo_134127
import Mathlib
open OMA.S_mo_134127 in
theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    show x 1 = 0 ∧ x 2 = 0
    by_cases c = 0 <;> simp_all
  · rintro ⟨h1, h2⟩
    exact ⟨0, by ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2]⟩
  · intro T h1 h2
    refine ⟨T 0 0, ?_⟩
    rw [← Matrix.ext_iff] at h1 h2
    simp [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three, J, Matrix.conjTranspose_apply] at h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> grind
  · refine ⟨LinearMap.ker (LinearMap.proj 2 : V →ₗ[ℂ] ℂ), (Set.ssubset_iff_of_subset fun x hx => hx.2).2
      ⟨![0, 1, 0], by simp, fun h => by simp [axis] at h⟩,
      Set.ssubset_univ_iff.2 ((Set.ne_univ_iff_exists_notMem _).2 ⟨![0, 0, 1], by simp⟩), fun x _ => by
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
