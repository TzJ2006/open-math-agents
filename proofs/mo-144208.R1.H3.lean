import OMAReductions.R_mo_144208_R1

private lemma three_pow_mod_eight (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private lemma tail_lt_four_pow {a : ℕ} (ha : 2 ≤ a) : 1 + 2 ^ a + 3 ^ a < 4 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ, pow_succ, pow_succ]
    omega

theorem OMA.solution : OMA.R_mo_144208_R1.H3 := by
  intro a b c ha hb hc heq
  rcases lt_or_ge b 3 with hb3 | hb3
  · obtain rfl : b = 2 := by omega
    rcases lt_or_ge a 2 with ha2 | ha2
    · obtain rfl : a = 1 := by omega
      rcases lt_or_ge c 4 with hc4 | hc4
      · obtain rfl : c = 3 := by omega
        rfl
      · linarith [Nat.pow_le_pow_right (show 0 < 4 by decide) hc4,
          (Nat.le_add_left (4 ^ c) (1 + 2 ^ c + 3 ^ c)).trans heq.ge]
    · have h : 1 + 2 ^ a + 3 ^ a + 4 ^ a < 2 * 4 ^ a := by have := tail_lt_four_pow ha2; omega
      have : 4 ^ (a * 2 + 1) ≤ 4 ^ c := Nat.pow_le_pow_right (by norm_num) hc
      rw [pow_succ, pow_mul] at this
      nlinarith [Nat.mul_lt_mul'' h h, (Nat.le_add_left (4 ^ c) (1 + 2 ^ c + 3 ^ c)).trans heq.ge]
  · exfalso
    have := three_pow_mod_eight a
    have h2 : 2 ∣ 1 + 2 ^ a + 3 ^ a + 4 ^ a := by
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ 2, pow_succ 4]
      omega
    have h8 : 8 ∣ _ := heq ▸ (pow_dvd_pow_of_dvd h2 3).trans (pow_dvd_pow _ hb3)
    obtain ⟨e, rfl⟩ : ∃ e, c = e + 3 := ⟨c - 3, by have := Nat.mul_le_mul ha hb3; omega⟩
    have := three_pow_mod_eight (e + 3)
    rw [pow_add 2, pow_add 4] at h8
    norm_num at h8
    omega
