module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Two-slot contact counts

The full coefficient arrays and the coefficient arrays free at each mark
outnumber all prescribed low-degree coefficients. Finite pigeonhole produces
a nonzero source term. The last estimates track the simultaneous row weights.
-/

@[expose] public section

namespace Singmaster.Contact

open Fintype

/-- Pairs of natural exponents with sum strictly less than n. -/
abbrev Tri (n : ℕ) := Σ i : Fin (n+1), Fin i.val

theorem twice_card_tri (n : ℕ) : 2 * card (Tri n) = (n+1)*n := by
  simp only [Tri, card_sigma, card_fin]
  rw [Nat.mul_comm 2, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id_mul_two]
  rfl

abbrev Source (p h₁ h₂ : ℕ) :=
  Tri 359 × Fin (h₁*p) × Fin (h₂*p) × Fin 3200 × Fin 3200

abbrev Marks (h₁ h₂ : ℕ) := Fin h₁ × Fin h₂

abbrev Low (p : ℕ) := Tri (400*p) × Fin 3200 × Fin 3200

abbrev Free (p : ℕ) := Tri (200*p) × Fin 3000 × Fin 3000

/-- Each mark contributes one free polynomial of base degree below 200p. -/
theorem slots {p h₁ h₂ : ℕ} (hp : 0 < p) (h₁p : 0 < h₁) (h₂p : 0 < h₂) :
    card (Marks h₁ h₂) * card (Low p) <
      card (Source p h₁ h₂) + card (Marks h₁ h₂) * card (Free p) := by
  simp only [Marks, Low, Source, Free, card_prod, card_fin]
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  rw [Nat.mul_add, Nat.mul_left_comm 2 (h₁ * h₂), Nat.mul_left_comm 2 (h₁ * h₂),
      ← Nat.mul_assoc 2 (card (Tri (400*p))), ← Nat.mul_assoc 2 (card (Tri (200*p))),
      ← Nat.mul_assoc 2 (card (Tri 359)), twice_card_tri, twice_card_tri, twice_card_tri]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  apply lt_of_lt_of_eq (Nat.lt_add_of_pos_right (show
    0 < h₁ * h₂ * (45017600000*r^2 + 87739200000*r + 42721600000) by positivity))
  rw [Nat.succ_eq_add_one]
  ring

/-- Counting equal images gives a nonzero coefficient vector subject to a prescribed
free subspace at each mark. It suffices that the coefficient group be finite. -/
theorem auxiliary {K I A L J : Type*} [Fintype K] [Nontrivial K] [AddCommGroup K]
    [Fintype I] [Fintype A] [Fintype L] [Fintype J]
    (h : card A * card L < card I + card A * card J)
    (translate : (I → K) →+ (A → L → K)) (save : (J → K) →+ (L → K))
    (hinj : Function.Injective save) :
    ∃ c, c ≠ 0 ∧ ∀ a, ∃ w, translate c a = save w := by
  classical
  let T : ((I → K) × (A → J → K)) → (A → L → K) :=
    fun z a => translate z.1 a - save (z.2 a)
  have less : card (A → L → K) < card ((I → K) × (A → J → K)) := by
    simp only [card_prod, card_fun, ← Nat.pow_mul, ← Nat.pow_add]
    rw [Nat.mul_comm (card L), Nat.mul_comm (card J)]
    exact (Nat.pow_lt_pow_iff_right one_lt_card).mpr h
  obtain ⟨⟨x, v⟩, ⟨y, w⟩, ne, eq⟩ := exists_ne_map_eq_of_card_lt T less
  have rel (a : A) : translate x a - save (v a) = translate y a - save (w a) :=
    congrFun eq a
  have ne' : x ≠ y := by
    rintro rfl
    exact ne (Prod.ext rfl (funext fun a => hinj (sub_right_inj.mp (rel a))))
  refine ⟨x-y, sub_ne_zero.mpr ne', fun a => ⟨v a - w a, ?_⟩⟩
  rw [map_sub, Pi.sub_apply, map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp (rel a)

/-- The row exponent can gain at most 3200p from eliminating the positive slot. -/
theorem one_weight {p h m a u : ℕ} (hm : 1000 ≤ m) (hh : 50*h ≤ 51*m)
    (ha : a ≤ (u+1)*h*p + 3200*p) :
    50*a ≤ (51*(u+1)+160)*p*m := by
  calc
    50*a ≤ 50*((u+1)*h*p + 3200*p) := Nat.mul_le_mul_left _ ha
    _ = (u+1)*p*(50*h) + 160*p*1000 := by ring
    _ ≤ (u+1)*p*(51*m) + 160*p*m :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hh) (Nat.mul_le_mul_left _ hm)
    _ = _ := by ring

/-- A translated monomial has joint base weight at most 375p. -/
theorem joint_weight {p h₁ h₂ m n a b u v : ℕ}
    (hm : 1000 ≤ m) (hn : 1000 ≤ n) (hh₁ : 50*h₁ ≤ 51*m) (hh₂ : 50*h₂ ≤ 51*n)
    (huv : u+v < 359) (ha : a ≤ (u+1)*h₁*p + 3200*p) (hb : b ≤ (v+1)*h₂*p + 3200*p) :
    a*n + b*m ≤ 375*p*m*n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 50 by decide)
  calc
    50 * (a*n+b*m) = 50*a*n + 50*b*m := by ring
    _ ≤ (51*(u+1)+160)*p*m*n + (51*(v+1)+160)*p*n*m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (one_weight hm hh₁ ha))
        (Nat.mul_le_mul_right _ (one_weight hn hh₂ hb))
    _ = (51*(u+1)+160 + (51*(v+1)+160)) * (p*m*n) := by ring
    _ ≤ (50*375)*(p*m*n) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem contact_loss {p a b : ℕ} (ha : a ≤ 8*p) (hb : b ≤ p) :
    2*(a+b) + 382*p ≤ 400*p := by omega

end Singmaster.Contact
