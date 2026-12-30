module

public import Schedule.TowerFloor

/-!
# A five-level power tower for the numerical cap
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Contact.Elimination

/-- Iterated exponentiation with base two. -/
def E : ℕ → ℕ → ℕ
  | 0, m => m
  | i+1, m => 2^(E i m)

theorem succPower (k : ℕ) : 2^k + 1 ≤ 2^(k+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _

theorem power_margin (x n m : ℕ) (hx : 201 ≤ x) (hn : n + 1 ≤ m) :
    (2^(x^n))^201 ≤ 2^(x^m) := by
  rw [← Nat.pow_mul]
  have hp : 0 < x := Nat.lt_of_lt_of_le (by decide) hx
  exact Nat.pow_le_pow_right (by decide) (((Nat.mul_le_mul_left _ hx).trans_eq
    (Nat.pow_succ x n).symm).trans (Nat.pow_le_pow_right hp hn))

theorem cutoff_succ {x y n : ℕ} [Fact (1000000000 ≤ y)] (h : H y n)
    (hy : y = 2^(x^90000)) (hx : 201 ≤ x) : n+1 ≤ 2^(2^(x^90001)) := by
  have hlo := (Nat.add_le_add_right h 1).trans (succPower _)
  have h₁ : y^200+1 ≤ y^201 := by
    have hp := x0 (x := y)
    have he := Nat.add_le_add_left (Nat.one_le_pow 200 y hp) (y^200)
    rw [← Nat.mul_two] at he
    exact he.trans (Nat.mul_le_mul_left _ (x2 (x := y)))
  have h₂ : y^201 ≤ 2^(x^90001) := by
    rw [hy]
    exact power_margin x 90000 90001 hx (by decide)
  exact hlo.trans (Nat.pow_le_pow_right (by decide) (h₁.trans h₂))

theorem upper {x y D U : ℕ} [Fact (1000000000 ≤ y)]
    (h : H y (arithmetic D U).cutoff) (hy : y = 2^(x^90000)) (hx : 201 ≤ x) :
    upperBound D U ≤ 2^(2^(x^90001)) :=
  cutoff_succ h hy hx

theorem grow {x : ℕ} [h : Fact (1000000000 ≤ x)] (hA : L x contactBudget 1025) :
    exponent ≤ 2^(2^(x^90001)) := by
  have : Fact (1000000000 ≤ 2^(x^90000)) := large x 90000 (by decide)
  exact upper (cutoff hA) rfl (Nat.le_trans (by decide) h.out)

theorem baseFact {k : ℕ} (hk : 30 ≤ k) : Fact (1000000000 ≤ 2^k) :=
  ⟨(show 1000000000 ≤ 2^30 by decide).trans (Nat.pow_le_pow_right (by decide) hk)⟩

theorem contactBase {a k n : ℕ} (ha : a ≤ 1000000000) (hk : 30 ≤ k)
    (hn : n ≤ k*1024) : L (2^k) (a*2^n) 1025 := by
  have : Fact (1000000000 ≤ 2^k) := baseFact hk
  have h : L (2^k) (2^n) 1024 := by
    rw [L, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hn
  exact (lit _ a ha).prod h

theorem substitute {k m : ℕ} (hk : 30 ≤ k) (hm : k * 90001 ≤ m)
    (h : L (2^k) contactBudget 1025) : exponent ≤ E 3 m := by
  have : Fact (1000000000 ≤ 2^k) := baseFact hk
  have hb := grow h
  rw [← Nat.pow_mul] at hb
  exact hb.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hm)))

theorem exponent_le : exponent ≤ E 3 999999999 :=
  substitute (k := 10000) (by decide) (by decide)
    (contactBase (a := 960000000) (n := 2) (by decide) (by decide) (by decide))

theorem twice (k : ℕ) : 2^k * 2 ≤ 2^(k+1) := (Nat.pow_succ _ _).symm.le

theorem expand (m : ℕ) : (E 3 m)^2 ≤ E 3 (m+1) := by
  change (2^(2^(2^m)))^2 ≤ 2^(2^(2^(m+1)))
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    ((twice _).trans (Nat.pow_le_pow_right (by decide) (succPower m)))

theorem lower (m i : ℕ) : m ≤ E i m := by
  induction i with
  | zero => exact le_rfl
  | succ i hi => exact hi.trans Nat.lt_two_pow_self.le

theorem polynomial {B Y : ℕ} (hB : B+1 ≤ Y) (hY : 2 ≤ Y) :
    2*(B+(Y+2)+(B+1)^2) ≤ Y^8 := by
  have h₀ : 0 < Y := Nat.lt_of_lt_of_le (by decide) hY
  have h₁ : Y ≤ Y^2 := Nat.le_self_pow (by decide) _
  have h₂ := Nat.pow_le_pow_left hB 2
  calc
    _ ≤ 8*Y^2 := by omega
    _ ≤ Y^6*Y^2 := Nat.mul_le_mul_right _
      ((show 8 ≤ 2^6 by decide).trans (Nat.pow_le_pow_left hY _))
    _ = Y^8 := (Nat.pow_add Y 6 2).symm

theorem simple (B : ℕ) : capOf B ≤ 2^(2^(5000000*B+3)) := by
  have h₁ : B+1 ≤ 2^(2^(5000000*B)) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_left B (by decide : 0 < 5000000)).trans Nat.lt_two_pow_self.le))
  have h₂ : 2 ≤ 2^(2^(5000000*B)) :=
    (Nat.pow_one 2).symm.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by decide)))
  apply (polynomial h₁ h₂).trans_eq
  rw [← Nat.pow_mul, Nat.pow_add 2 (5000000*B) 3]

theorem finish {B m : ℕ} (hm : 5000003 ≤ m) (hb : B ≤ E 3 m) :
    capOf B ≤ E 5 (m+1) := by
  have hx := hm.trans (lower m 3)
  have h : 5000000*B + 3 ≤ E 3 (m+1) := calc
    _ ≤ 5000003 * E 3 m := by omega
    _ ≤ E 3 m * E 3 m := Nat.mul_le_mul_right _ hx
    _ ≤ _ := (Nat.pow_two (E 3 m)).symm.le.trans (expand m)
  exact (simple B).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h))

theorem cap_le : cap ≤ E 5 1000000000 := finish (m := 999999999) (by decide) exponent_le


end Singmaster.Numerals.Tower
