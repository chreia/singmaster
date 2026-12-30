module

public import Schedule.TowerProduct

/-!
# Extracting an upper bound for the common value
-/

@[expose] public section

namespace Singmaster.Overlap

variable {t D L R w K M n m : ℕ}

theorem root (hp : 0 < t) (hr : 0 < R) (hw : 0 < w)
    (h : t^(w^2) ≤ (t^w*R^(w^2))^L)
    (h1 : L*K ≤ 3*w) (h2 : L*K ≤ (K+3)*M) :
    t^K ≤ t^3 * R^((K+3)*M) := by
  apply (Nat.pow_le_pow_iff_left (Nat.pow_pos hw : 0 < w^2).ne').mp
  rw [Nat.pow_right_comm]
  apply (Nat.pow_le_pow_left h K).trans
  rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow]
  apply Nat.mul_le_mul
  · rw [← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right hp
    exact (Nat.mul_le_mul_left w h1).trans_eq (by ring)
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ (w^2)]
  exact Nat.pow_le_pow_right hr (Nat.mul_le_mul_left _ h2)

theorem absorb (hk : 0 < K) (hr : R ≤ 2^K) (ht : t ≤ 2^(2*K*M))
    (h : t^K ≤ t^3 * R^((K+3)*M)) : t ≤ (512*R)^M := by
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  apply h.trans
  rw [Nat.add_mul,Nat.pow_add, Nat.mul_comm (R^(K*M)), ← mul_assoc]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left ht 3)
    (Nat.pow_le_pow_left hr (3*M)))).trans_eq
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_pow, Nat.mul_pow (512^M)]
  rw [show (512:ℕ) = 2^9 by decide, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 2 <;> ring

theorem value_lower (h : Left t n m) (hm : M ≤ m) (hm' : m ≤ 2*M)
    (hr : 0 < R) (hn : 32768*M*R ≤ n) : (512*R)^M < t := by
  have hp := h.1.1
  have h₁ : m*(512*R) < n+1-m := by
    have h₂ : m*(512*R) ≤ 1024*M*R :=
      (Nat.mul_le_mul_right _ hm').trans_eq (by ring)
    have h₃ : m ≤ 2*M*R := hm'.trans (Nat.le_mul_of_pos_right _ hr)
    rw [Nat.mul_assoc] at hn h₂ h₃
    omega
  apply (Nat.pow_le_pow_right (Nat.mul_pos (by decide) hr : 0 < 512*R) hm).trans_lt
  apply Nat.lt_of_mul_lt_mul_left (a := m^m)
  rw [← Nat.mul_pow]
  apply (Nat.pow_lt_pow_left h₁ hp.ne').trans_le
  apply (Nat.pow_sub_le_descFactorial n m).trans
  rw [Nat.descFactorial_eq_factorial_mul_choose, h.1.2.2]
  exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)

theorem crowded {S : Finset Position} (h : Box S t D (M+3*D) R)
    (hk : 3 ≤ K) (hm : K*D ≤ M) (hm' : M ≤ 2*K*D)
    (hR : R ≤ 2^K) (ht : t ≤ 2^(2*K*M)) (hl : (512*R)^M < t) :
    S.card ≤ K^2 := by
  by_contra! hc
  have hw : 0 < S.card*D := Nat.mul_pos (by omega) h.depth
  have h₁ : (M+3*D)*K ≤ 3*(S.card*D) := calc
    _ ≤ (2*K*D + K*D)*K :=
      Nat.mul_le_mul_right _ (Nat.add_le_add hm' (Nat.mul_le_mul_right _ hk))
    _ = 3*(K^2*D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc.le)
  have h₂ : (M+3*D)*K ≤ (K+3)*M := calc
    _ = K*M+3*(K*D) := by ring
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _
  exact hl.not_ge (absorb (by omega : 0 < K) hR ht (root h.pos h.size hw h.bound h₁ h₂))

end Singmaster.Overlap
