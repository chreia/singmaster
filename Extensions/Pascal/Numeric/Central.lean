module

public import Pascal.Numeric.Main

/-!
# Isolation of central binomial coefficients in the interior

A second left-half representation of a central value must have a lower
index smaller by enough to force a quadratic spacing bound. The interior
power gap then rules it out above the same threshold as the two-point count.
-/

@[expose] public section

namespace Singmaster.Numeric

variable {t m N k : ℕ}

/-- The center has the largest lower index among left-half representations. -/
theorem central_index_le (h : Left t (2*m) m) (h' : Left t N k) : k ≤ m := by
  by_contra! hk
  have hn := Carry.row_le h h' hk
  have hn' := h'.2
  omega

/-- Each strict decrease in lower index from the center increases the row. -/
theorem central_row_lt (h : Left t (2*m) m) (h' : Left t N k) (hk : k < m) :
    2*m < N := by
  have hn := Carry.row_le h' h hk
  suffices 2*m ≠ N from lt_of_le_of_ne hn this
  intro he
  have hr := Nearby.exact_ratio (a := 0) (b := m-k) h h' (by omega) (by omega)
  rw [← he, show 2*m-k = m+0+(m-k) by omega] at hr
  have hu := Nearby.upper_strict (a := 0) (b := m-k) (u := m) (n := 2*m)
    h.1.1 (by omega) (by omega) (by omega) hr
  simp at hu

/-- The homogeneous Bernoulli inequality uses only integer arithmetic. -/
private theorem double_bound {x y d : ℕ} (hx : 0 < x) (hy : y ≤ x)
    (hd : 2*d*(x-y) ≤ x) : x^d ≤ 2*y^d := by
  have bern (r : ℕ) : x^r*x ≤ y^r*x + r*(x-y)*x^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hz : x-y+y = x := by omega
      have he := congrArg (fun a => y^r*x*a) hz
      have ht := Nat.mul_le_mul_right (x*(x-y)) (Nat.pow_le_pow_left hy r)
      rw [pow_succ, pow_succ]
      nlinarith [Nat.mul_le_mul_right x ih]
  apply Nat.le_of_mul_le_mul_right _ hx
  nlinarith [bern d, Nat.mul_le_mul_right (x^d) hd]

/-- A central collision forces a gap of at least half the square root of
the smaller index. -/
theorem central_gap (h : Left t (2*m) m) (h' : Left t N k) (hk : k < m) :
    k < 4 * (N-2*m+(m-k))^2 := by
  have hn := central_row_lt h h' hk
  let a := N-2*m
  let b := m-k
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have hA : 2*m+a = N := by unfold a; omega
  have hB : k+b = m := by unfold b; omega
  have hr := Nearby.exact_ratio h h' hA hB
  have hl : N^a*k^b < (N-k)^(a+b) := by
    apply Nearby.lower_strict (Nat.sub_le _ _) (by omega) hb (by omega)
    rwa [hB]
  have hi : 2*k^(a+b) ≤ N^a*k^b := by
    have h₂ : 2*k^a ≤ N^a := by
      apply le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow ha.ne' 2))
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h'.2 _
    rw [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ h₂
  have hg : N-k < 2*(a+b)*(N-k-k) := by
    by_contra! hd
    exact (hi.trans_lt hl).not_ge (double_bound (by omega) (by omega) hd)
  calc
    k ≤ N-k := by omega
    _ < _ := hg
    _ ≤ 2*(a+b)*(2*(a+b)) := Nat.mul_le_mul_left _ (by omega)
    _ = 4*(a+b)^2 := by ring

/-- Above the power-gap cutoff on the index, a central value has no
other left-half representation whose row is bounded by that power. -/
theorem central_index_small {C : ℕ} (hc : 0 < C)
    (h : Left t (2*m) m) (h' : Left t N k) (hk : k < m) (hN : N ≤ k^C) :
    k < 2^(2^(5000000*C)) := by
  by_contra! hx
  have hn := central_row_lt h h' hk
  let d := N-2*m+(m-k)
  have hd : 2 ≤ d := by unfold d; omega
  have hs : 4*d^2 ≤ d^50 := by
    calc
      _ ≤ d^2*d^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2)
      _ = d^4 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact (central_gap h h' hk).not_ge (hs.trans (power_gap hc h' h hx hk hN).le)

/-- The threshold agrees with `two_interior`, including the case of exponent zero. -/
theorem central_unique_at (C : ℕ) (ht : 2^((2^(2^(5000000*(C+1))))^(C+1)) ≤ t)
    (h : Left t (2*m) m) (h' : Left t N k) (hN : N ≤ k^C) :
    N = 2*m ∧ k = m := by
  rcases (central_index_le h h').eq_or_lt with he | hk
  · subst k
    exact ⟨h'.unique_row h, rfl⟩
  · have hu : N ≤ k^(C+1) := hN.trans (Nat.pow_le_pow_right h'.1.1 (Nat.le_succ C))
    have hb := central_index_small (Nat.succ_pos C) h h' hk hu
    have hr := hu.trans (Nat.pow_le_pow_left hb.le (C+1))
    have ht' := (Nat.choose_lt_two_pow N k (h'.1.1.trans h'.1.2.1)).trans_le
      (Nat.pow_le_pow_right (by decide) hr)
    exact (ht'.not_ge (ht.trans_eq h'.1.2.2.symm)).elim

theorem central_unique (C : ℕ) : ∃ B : ℕ, ∀ ⦃t m N k : ℕ⦄, B ≤ t →
    Left t (2*m) m → Left t N k → k < m → N ≤ k^C → False := by
  refine ⟨2^((2^(2^(5000000*(C+1))))^(C+1)), ?_⟩
  intro t m N k ht h h' hk hN
  exact hk.ne (central_unique_at C ht h h' hN).2

/-- A central representation leaves at most one pair in the prescribed interior. -/
theorem central_interior_count (C : ℕ) (ht : 2^((2^(2^(5000000*(C+1))))^(C+1)) ≤ t)
    (h : Left t (2*m) m) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^C).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨N,k⟩ h₁ ⟨N',k'⟩ h₂
  obtain ⟨hx,hn⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hx',hn'⟩ := Finset.mem_filter.mp h₂
  obtain ⟨hN,hk⟩ := central_unique_at C ht h (mem_leftPairs.mp hx) hn
  obtain ⟨hN',hk'⟩ := central_unique_at C ht h (mem_leftPairs.mp hx') hn'
  exact Prod.ext (hN.trans hN'.symm) (hk.trans hk'.symm)

end Singmaster.Numeric
