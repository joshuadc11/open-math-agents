import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R2
import Mathlib.Tactic

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H2.R2
-- Credit: @joshuadc11
-- H2 := ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

private lemma two_pow_two_mul_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R2.H2 := by
  intro p e
  constructor
  · rintro ⟨hp, k, rfl⟩
    have hpow : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp, pow_add, pow_one, Nat.mul_mod, two_pow_two_mul_mod3 k]
    omega
  · rintro (hp | ⟨hp, k, hk⟩)
    · have hpow : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, one_pow]
        norm_num
      omega
    · have he : e = 2 * k := by omega
      have hpow : p ^ e % 3 = 1 := by
        rw [he, Nat.pow_mod, hp, two_pow_two_mul_mod3 k]
      omega
