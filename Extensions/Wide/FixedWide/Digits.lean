module

public import Pascal.Products.System

/-!
# A numeral for the short row

The positions through a−1 are ordinary digits. Position a contains the
entire remaining quotient. This gives unconditional reconstruction and
the usual digit bounds as soon as the radix is sufficiently large.
-/

@[expose] public section

namespace Singmaster.FixedWide

variable {a k n t q : ℕ}

abbrev Inputs (a : ℕ) := Fin (a+1) ⊕ Fin 4

def combine {R : Type*} [CommRing R] (z : Inputs a → R) : R :=
  ∑ i : Fin (a+1), z (.inl i) * z (.inr 1)^i.val

def unpack {R : Type*} [CommRing R] (z : Inputs a → R) : Fin 4 → R :=
  ![z (.inr 0), combine z, z (.inr 2), z (.inr 3)]

structure Numeral (a : ℕ) where
  radix : ℕ
  digit : Fin (a+1) → ℤ

namespace Numeral

def value (z : Numeral a) : ℤ :=
  ∑ i, z.digit i * (z.radix : ℤ)^i.val

def raw (b : ℕ) : (a : ℕ) → ℕ → Fin (a+1) → ℕ
  | 0, n => fun _ => n
  | a+1, n => Fin.cases (n%b) (raw b a (n/b))

theorem raw_value (b a n : ℕ) :
    ∑ i : Fin (a+1), raw b a n i * b^i.val = n := by
  induction a generalizing n with
  | zero => simp [raw]
  | succ a ih =>
    rw [Fin.sum_univ_succ]
    simp only [raw, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
      pow_zero, mul_one, pow_succ, ← Nat.mul_assoc, ← Finset.sum_mul]
    rw [ih, Nat.mul_comm (n/b), Nat.mod_add_div]

theorem raw_lt {b : ℕ} (hb : 0 < b) (hn : n < b^(a+1)) (i : Fin (a+1)) :
    raw b a n i < b := by
  induction a generalizing n with
  | zero => simpa [raw] using hn
  | succ a ih =>
    cases i using Fin.cases with
    | zero => simpa only [raw, Fin.cases_zero] using Nat.mod_lt n hb
    | succ i =>
      simp only [raw, Fin.cases_succ]
      exact ih ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← Nat.pow_succ])) i

def make (b a n : ℕ) : Numeral a := ⟨b, fun i => raw b a n i⟩

@[simp] theorem make_value (b a n : ℕ) : (make b a n).value = (n : ℤ) := by
  simp only [make, value]
  exact_mod_cast raw_value b a n

def root (t N : ℕ) : ℕ :=
  Nat.findGreatest (fun b => b^N ≤ t) t - 1

theorem root_le {N : ℕ} (ht : 0 < t) :
    (root t N + 1)^N ≤ t := by
  have h₁ : 1 ≤ Nat.findGreatest (fun b => b^N ≤ t) t :=
    Nat.le_findGreatest ht (by simp; omega)
  rw [root, Nat.sub_add_cancel h₁]
  exact Nat.findGreatest_spec (P := fun b => b^N ≤ t) ht (by simp; omega)

theorem root_ge {N B : ℕ} (hN : 0 < N) (ht : (B+1)^N ≤ t) :
    B ≤ root t N := by
  have hl := (Nat.le_self_pow hN.ne' (B+1)).trans ht
  have he : B+1 ≤ Nat.findGreatest (fun b => b^N ≤ t) t := Nat.le_findGreatest hl ht
  unfold root
  omega

theorem lt_root {N : ℕ} (hN : 0 < N) : t < (root t N + 2)^N := by
  by_contra! h
  have he := root_ge (B := root t N+1) hN h
  omega

def digitFloor (k a : ℕ) : ℕ := (2*k*2^a+1)^(k*a)

theorem root_large (hk : 0 < k) (ha : 0 < a) (ht : digitFloor k a ≤ t) :
    2*k*2^a ≤ root t (k*a) := root_ge (Nat.mul_pos hk ha) ht

theorem value_bound (h : Left t n k) (ha : 0 < a) (ht : digitFloor k a ≤ t) :
    n < (root t (k*a))^(a+1) := by
  have hk := h.1.1
  have hkn := h.2
  let b := root t (k*a)
  have hb : 2*k*2^a ≤ b := root_large hk ha ht
  have hbl : 2 ≤ b := le_trans (le_trans (show 2 ≤ 2*k by omega)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))) hb
  have hn : n^k ≤ (2*k)^k*t := by
    calc
      _ ≤ (2*(n+1-k))^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^k * n.descFactorial k := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ ≤ 2^k * (k^k*t) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, h.1.2.2]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))
      _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]
  apply (Nat.pow_lt_pow_iff_left hk.ne').mp
  calc
    _ < (2*k)^k * (b+2)^(k*a) := hn.trans_lt
      (Nat.mul_lt_mul_of_pos_left (lt_root (Nat.mul_pos hk ha)) (by positivity))
    _ ≤ (2*k)^k * (2*b)^(k*a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (2*k*2^a * b^a)^k := by
      rw [Nat.mul_comm k a, Nat.pow_mul, Nat.mul_pow 2 b, Nat.mul_assoc (2*k), ← Nat.mul_pow]
    _ ≤ _ := by
      rw [Nat.pow_succ', show root t (k*a) = b by rfl]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hb) _

theorem digit_small (h : Left t n k) (ha : 0 < a) (ht : digitFloor k a ≤ t)
    (i : Fin (a+1)) :
    ((make (root t (k*a)) a n).digit i).natAbs < root t (k*a) := by
  rw [make, Int.natAbs_natCast]
  have hb := root_large h.1.1 ha ht
  exact raw_lt (lt_of_lt_of_le (by have := h.1.1; positivity) hb) (value_bound h ha ht) i

end Numeral
end Singmaster.FixedWide
