import OMAStatements.S_mo_160889

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_160889.main := by
  intro p hp D _ hDinf _
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let b := Module.Basis.ofVectorSpace (ZMod p) D
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) D
  have : Infinite ι := by
    by_contra hnot
    have := not_infinite_iff_finite.mp hnot
    have := Fintype.ofFinite ι
    exact not_finite_iff_infinite.2 hDinf (Finite.of_equiv _ b.equivFun.toEquiv.symm)
  have hcardDual : #D < #(D →ₗ[ZMod p] ZMod p) := by
    rw [← mk_congr (b.constr (ZMod p)).toEquiv, mk_congr b.repr.toEquiv, mk_finsupp_of_infinite,
      max_eq_left ((lt_aleph0_of_finite _).le.trans (aleph0_le_mk ι)), mk_arrow]
    simp only [lift_id]
    exact (cantor #ι).trans_le (power_le_power_right (by rw [mk_fintype, ZMod.card]; exact_mod_cast hp.out.two_le : (2 : Cardinal) ≤ #(ZMod p)))
  let i₀ := Classical.arbitrary ι
  let h : D →ₗ[ZMod p] ZMod p := b.coord i₀
  have h_bi0 : h (b i₀) = 1 := by
    simp [h]
  obtain ⟨g, hg⟩ : ∃ g, ∀ c, h.comp (LinearMap.mulLeft (ZMod p) c) ≠ g := by
    by_contra! H
    exact not_le_of_gt hcardDual (mk_le_of_surjective H)
  let φ : (D × D) →ₗ[ZMod p] ZMod p :=
    g.comp (LinearMap.fst (ZMod p) D D) + h.comp (LinearMap.snd (ZMod p) D D)
  refine ⟨LinearMap.ker φ, ?_, ?_⟩
  · have hsurj_φ : Function.Surjective φ := by
      intro r
      refine ⟨r • (0, b i₀), ?_⟩
      rw [map_smul]
      simp [φ, h_bi0]
    exact (φ.quotKerEquivOfSurjective hsurj_φ).finrank_eq.trans (Module.finrank_self _)
  · intro U hU
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hkill : ∀ a : D, g (a * z.1) + h (a * z.2) = 0 := fun a => by
      simpa [φ] using hU _ (U.smul_mem a hz)
    by_cases hx : z.1 = 0
    · ext
      · exact hx
      by_contra hy
      simpa [hx, mul_assoc, inv_mul_cancel₀ (show z.2 ≠ 0 from hy), h_bi0] using hkill (b i₀ * z.2⁻¹)
    · refine absurd ?_ (hg (-(z.2 * z.1⁻¹)))
      ext w
      have h0 := hkill (w * z.1⁻¹)
      rw [mul_assoc, inv_mul_cancel₀ hx, mul_one] at h0
      show h (-(z.2 * z.1⁻¹) * w) = g w
      rw [show -(z.2 * z.1⁻¹) * w = -(w * z.1⁻¹ * z.2) by ring, map_neg]
      linear_combination -h0
