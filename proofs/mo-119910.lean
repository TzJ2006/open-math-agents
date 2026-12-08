import OMAStatements.S_mo_119910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  set a : AddCircle (1:ℝ) := ((√2 : ℝ) : AddCircle (1:ℝ)) with ha_def
  have ha : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff, ha_def, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
    exact fun q hq => irrational_sqrt_two ⟨q, hq.trans (div_one _)⟩
  let φ : ℚ →+ AddCircle (1:ℝ) := (QuotientAddGroup.mk' _).comp (Rat.castHom ℝ).toAddMonoidHom
  have hφ : ∀ q : ℚ, φ q = ((q : ℝ) : AddCircle (1:ℝ)) := fun q => rfl
  have hinfΛ : Infinite φ.range := by
    refine Set.infinite_coe_iff.mpr (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => φ (1 / ((n:ℚ) + 1))) ?_ ?_)
    · intro m n hmn
      have h1 : ∀ k : ℕ, addOrderOf (φ (1 / ((k:ℚ) + 1))) = k + 1 := by
        intro k
        rw [hφ]
        have := AddCircle.addOrderOf_period_div (p := (1:ℝ)) (n := k + 1) (by omega)
        push_cast at this ⊢
        exact this
      have := congrArg addOrderOf hmn
      simp only [h1] at this
      omega
    · exact fun n => ⟨_, rfl⟩
  have htor : ∀ x ∈ φ.range, IsOfFinAddOrder x := by
    rintro x ⟨q, rfl⟩
    rw [← addOrderOf_pos_iff, hφ, ← mul_one (q : ℝ), AddCircle.addOrderOf_coe_rat]
    exact q.den_pos
  refine ⟨AddSubgroup.zmultiples a, φ.range, ?_, ?_, ?_, ?_, ?_, hinfΛ, ⟨a, AddSubgroup.mem_zmultiples a, ha, rfl⟩, htor⟩
  · rw [AddSubgroup.coe_zmultiples, ← DenseRange]
    exact AddCircle.denseRange_zsmul_iff.mpr ha
  · rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples]
    intro b hb heq
    have := (addOrderOf_pos_iff.mp (Nat.pos_of_ne_zero hb)).finite_zmultiples
    rw [← heq] at this
    exact Set.infinite_coe_iff.mp hinfΛ this
  · exact (show (AddSubgroup.zmultiples a : Set (AddCircle (1:ℝ))).Countable by
      rw [AddSubgroup.coe_zmultiples]; exact Set.countable_range _).to_subtype
  · exact Set.infinite_coe_iff.mpr (infinite_zmultiples.mpr (addOrderOf_eq_zero_iff.mp ha))
  · exact (show (φ.range : Set (AddCircle (1:ℝ))).Countable by
      rw [AddMonoidHom.coe_range]; exact Set.countable_range _).to_subtype
