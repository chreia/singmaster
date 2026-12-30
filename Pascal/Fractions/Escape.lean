module

public import Pascal.Fractions.Slopes

/-!
# Large primes cannot all come from a shorter interval

A binomial coefficient from a row between 2^100000 d and d² has
too much mass at large primes to be accounted for by a block of
length d/2 + 1. The block can also consist of all the terms divisible
by one fixed integer between 2 and 127.
-/

@[expose] public section

namespace Singmaster.Fractions

open Finset

variable {x d h y q v p : ℕ}

theorem short_power (hd : 0 < d) (hh : 3*h ≤ 2*d) (hb : 2^100000*d ≤ x) :
    2^(12*(2048*d)) * (8*(x/d+1))^h < x.choose d := by
  have ha : 2^100000 ≤ x/d := (Nat.le_div_iff_mul_le hd).mpr hb
  have h1 : 0 < x/d := Nat.div_pos (by simpa using (scale_down (by decide : 0 ≤ 100000) hb)) hd
  have hc : 8*(x/d+1) ≤ 2^4*(x/d) := by change 8*(x/d+1) ≤ 16*(x/d); omega
  calc
    _ ≤ 2^(12*(2048*d)) * (2^4*(x/d))^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc h)
    _ = 2^(12*(2048*d)+4*h) * (x/d)^h := by rw [mul_pow, ← pow_mul, pow_add, mul_assoc]
    _ < 2^(100000*(d-h)) * (x/d)^h := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega))
        (Nat.pow_pos h1)
    _ ≤ (x/d)^d := by
      rw [pow_mul]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)).trans_eq
        (by rw [← pow_add,Nat.sub_add_cancel (show h ≤ d by omega)])
    _ ≤ _ := lower_choose h1 (Nat.div_mul_le_self x d)

/-- A single short quotient interval cannot account for the numerator. -/
theorem escape (hd : 0 < d) (hb : 2^100000*d ≤ x) (hx : x ≤ d^2)
    (hq : 0 < q) (hl : q ≤ h) (hh : h ≤ d) (hy : 2*h ≤ y)
    (hsize : y ≤ 2*(x/d+1)*h) (hlen : 3*(h/q+1) ≤ 2*d)
    (hall : ∀ p : ℕ, p.Prime → 2048*d < p → p ∣ x.choose d →
      ∃ v : ℕ, v*q ≤ y ∧ y < v*q + h ∧ p ∣ v) : False := by
  have h₀ : d ≤ x := by simpa using (scale_down (by decide : 0 ≤ 100000) hb)
  have hs : x ≤ (2048*d)^2 := hx.trans (Nat.pow_le_pow_left (by omega) _)
  have han := large_prime_part h₀ (by omega) hs (Nat.choose_pos h₀) (dvd_refl _)
  apply (short_power hd hlen hb).not_ge
  apply han.trans
  apply Nat.mul_le_mul_left
  rw [show 8*(x/d+1) = 4*(2*(x/d+1)) by ring]
  apply quotient_product _ hq hl hy hsize
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨h3,h4,_⟩ := Nat.mem_primeFactors.mp h1
  have h5 := hall p h3 (by omega) h4
  exact ⟨h3, by omega, h5⟩

theorem no_capture (hd : 0 < d) (hb : 2^100000*d ≤ x) (hx : x ≤ d^2)
    (h₁ : 0 < q) (h₂ : q ≤ 128)
    (hall : ∀ p : ℕ, p.Prime → 2048*d < p → p ∣ x.choose d →
      ∃ v : ℕ, v ≤ x ∧ x < v+d ∧ p ∣ v ∧ q ∣ v ∧ (q = 1 → 2*v+d ≤ 2*x)) :
    False := by
  have hb' := scale_down (by decide : 7 ≤ 100000) hb
  change 128*d ≤ x at hb'
  have hd' : 128 ≤ d := Nat.le_of_mul_le_mul_right (hb'.trans (hx.trans_eq (sq d))) hd
  have hb0 : x ≤ (x/d+1)*d := ((Nat.div_lt_iff_lt_mul hd).mp (lt_add_one _)).le
  by_cases hq : q = 1
  · subst q
    have hsize : x-d+d/2 ≤ 2*(x/d+1)*(d/2+1) := by
      rw [mul_comm 2,mul_assoc]
      exact (show x-d+d/2 ≤ x by omega).trans (hb0.trans
        (Nat.mul_le_mul_left _ (by omega)))
    refine escape hd hb hx (by decide : 0 < 1) (by omega) (by omega)
      (by omega) hsize (by rw [Nat.div_one]; omega) ?_
    intro p hp hbig h
    obtain ⟨v,hv,hv',hpv,_,he⟩ := hall p hp hbig h
    have h₂ := he rfl
    refine ⟨v,?_,?_,hpv⟩ <;> rw [mul_one] <;> omega
  · have hsize : x ≤ 2*(x/d+1)*d := hb0.trans (Nat.mul_le_mul_right _ (by omega))
    have hlen : 3*(d/q+1) ≤ 2*d := by
      have h3 := Nat.mul_le_mul_left (d/q) (show 2 ≤ q by omega)
      have h4 := Nat.div_mul_le_self d q
      rw [mul_comm _ 2] at h3
      omega
    refine escape hd hb hx h₁ (by omega) le_rfl (by omega) hsize hlen ?_
    intro p hp hbig h
    obtain ⟨v,hv,hv',hpv,hqv,_⟩ := hall p hp hbig h
    obtain ⟨i,rfl⟩ := hqv
    have hnot : ¬p ∣ q := fun hw => (show q < p by omega).not_ge (Nat.le_of_dvd h₁ hw)
    exact ⟨i, by rwa [mul_comm], by rwa [mul_comm i], (hp.dvd_mul.mp hpv).resolve_left hnot⟩

end Singmaster.Fractions
