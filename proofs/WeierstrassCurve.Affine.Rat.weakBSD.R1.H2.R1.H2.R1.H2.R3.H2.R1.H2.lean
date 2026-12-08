import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H2.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∀ (G : ℂ → ℂ) (r a : ℕ), AnalyticAt ℂ G 1 → meromorphicOrderAt G 1 = (a : WithTop ℤ) → (∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^r * G z) → r % 2 = a % 2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro G r a hG ha hfe
  have ha' : meromorphicOrderAt G 1 = ((a : ℤ) : WithTop ℤ) := by rw [ha]; rfl
  obtain ⟨g, hg, hg1, hev⟩ := (meromorphicOrderAt_eq_int_iff hG.meromorphicAt).1 ha'
  have htend : Filter.Tendsto (fun z : ℂ => 2 - z) (nhdsWithin 1 {1}ᶜ) (nhdsWithin 1 {1}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by convert ((continuous_sub_left (2 : ℂ)).tendsto 1).mono_left nhdsWithin_le_nhds; norm_num)
      (eventually_nhdsWithin_of_forall fun z hz h => hz (by rw [Set.mem_singleton_iff] at h ⊢; linear_combination -h))
  have hev2 := htend.eventually hev
  have hfe' := hfe.filter_mono (nhdsWithin_le_nhds (s := {1}ᶜ))
  have hmain : ∀ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ,
      (-1 : ℂ) ^ a * g (2 - z) = (-1 : ℂ) ^ r * g z := by
    filter_upwards [hev, hev2, hfe', self_mem_nhdsWithin] with z h1 h2 h3 hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hz
    rw [h1, h2] at h3
    simp only [zpow_natCast, smul_eq_mul] at h3
    have hneg : (2 - z - 1 : ℂ) = -1 * (z - 1) := by ring
    rw [hneg, mul_pow] at h3
    have hpow : (z - 1) ^ a ≠ 0 := pow_ne_zero _ hz1
    apply mul_left_cancel₀ hpow
    linear_combination h3
  have hl : Filter.Tendsto (fun z : ℂ => (-1 : ℂ) ^ a * g (2 - z)) (nhdsWithin 1 {1}ᶜ)
      (nhds ((-1 : ℂ) ^ a * g 1)) := by
    have h : Filter.Tendsto (fun z : ℂ => g (2 - z)) (nhdsWithin 1 {1}ᶜ) (nhds (g 1)) :=
      (hg.continuousAt.tendsto).comp (htend.mono_right nhdsWithin_le_nhds)
    exact h.const_mul _
  have hr : Filter.Tendsto (fun z : ℂ => (-1 : ℂ) ^ r * g z) (nhdsWithin 1 {1}ᶜ)
      (nhds ((-1 : ℂ) ^ r * g 1)) :=
    ((hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).const_mul _
  have heq := tendsto_nhds_unique_of_eventuallyEq hl hr hmain
  have hsign : (-1 : ℂ) ^ a = (-1 : ℂ) ^ r := mul_right_cancel₀ hg1 heq
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two r] at hsign
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one r with h1 | h1 <;>
    first | omega | norm_num [h0, h1] at hsign
