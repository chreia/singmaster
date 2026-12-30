module

public import Wide.FixedWide.Degree
public import Wide.FixedWide.Tight

/-!
# Joint row degree and residual Witt degree before taking powers
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Graph Pair Decoder Majority Polarization.Witt MvPolynomial Slot
open Products (weights4 scale4)

def rowGrade (p a M k L : ℕ) : Increment → ℕ
  | .inl x => k*a*L
  | .inl y => a*(M*L)
  | .inl z => 0
  | .inl w => p*(a*(M*L))
  | .inr x | .inr y => M*(k*a)
  | .inr z | .inr w => 0

def freeGrade (p : ℕ) : Increment → ℕ
  | .inl x => 0
  | .inl y => 1
  | .inl z => p
  | .inl w => p+p
  | .inr x | .inr y => 0
  | .inr z | .inr w => p

variable {K : Type} [Field K] {p a M k L A B : ℕ} {F : Jet K}

theorem sum_row (p a M k L : ℕ) (i : Increment →₀ ℕ) :
    i.sum (fun s e => rowGrade p a M k L s * e) =
    (i (.inl x)*k+(i (.inl y)+p*i (.inl w))*M)*(a*L) +
      (i (.inr x) + i (.inr y))*(M*(k*a)) := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type, slot_univ]
  simp [rowGrade]
  ring

theorem sum_free (p : ℕ) (i : Increment →₀ ℕ) :
    i.sum (fun s e => freeGrade p s * e) =
    i (.inl y) +
      p*(i (.inl z) + 2*i (.inl w) + i (.inr z) + i (.inr w)) := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type, slot_univ]
  simp [freeGrade]
  ring

theorem widen (hk : 0 < k) (h : Controlled p M k A B F) :
    Second.Tight p M k (A+B) B F := by
  refine ⟨h.mono (Nat.le_add_right _ _) le_rfl,?_⟩
  intro i hi
  have hw := (monomial_le_degreeOf (.inl w) hi).trans
    (Size.side h (.inl w) (by decide) (by decide))
  have hw' : i (.inl w) ≤ B := by simpa [width, Graph.pos, Graph.size, dx, dy, dv] using hw
  have h' := Nat.mul_le_mul_left (p*M) (hw'.trans (Nat.le_mul_of_pos_right _ hk))
  linarith only [Size.row h i hi,h']

theorem tight_row (h : Second.Tight p M k A B F) (hL : 2*B ≤ L) (a : ℕ) :
    Weighted (rowGrade p a M k L) ((A+1)*scale4 M (k*a) L*p) F := by
  intro i hi
  rw [sum_row]
  obtain ⟨_,_,hu,hv,_⟩ := width_cases p M k
  have hb : i (.inr x)+i (.inr y) ≤ L*p := by
    apply le_trans _ (Nat.mul_le_mul_right p hL)
    rw [two_mul,Nat.add_mul]
    refine Nat.add_le_add ?_ ?_
    · rw [← hu]
      exact (monomial_le_degreeOf _ hi).trans (Size.side h.1 _ (by decide) (by decide))
    · rw [← hv]
      exact (monomial_le_degreeOf _ hi).trans (Size.side h.1 _ (by decide) (by decide))
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ (h.2 i hi)) (Nat.mul_le_mul_right _ hb)).trans
  unfold scale4
  exact le_of_eq (by ring)

theorem tight_free (h : Second.Tight p M k A B F) (hM : 0 < M) :
    Weighted (freeGrade p) ((A*k+5*B)*p) F := by
  intro i hi
  rw [sum_free]
  obtain ⟨_,_,_,_,hz,hw,hz',hw'⟩ := width_cases p M k
  have hs (s : Increment) (hx : s ≠ .inl x) (hy : s ≠ .inl y)
      (he : width p M k s = 1) : i s ≤ B := by
    have hh := (monomial_le_degreeOf s hi).trans (Size.side h.1 s hx hy)
    simpa only [he, mul_one] using hh
  have hsum : i (.inl z) + 2*i (.inl w) + i (.inr z) + i (.inr w) ≤ 5*B := by
    have h₁ := hs _ (by decide) (by decide) hz
    have h₂ := hs _ (by decide) (by decide) hw
    have h₃ := hs _ (by decide) (by decide) hz'
    have h₄ := hs _ (by decide) (by decide) hw'
    omega
  rw [Nat.add_mul, Nat.mul_comm (5 * B)]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left p hsum)
  apply Nat.le_of_mul_le_mul_right _ hM
  apply ((Nat.le_add_left _ _).trans (Size.row h.1 i hi)).trans
  exact le_of_eq (by ring)

end Singmaster.FixedWide
