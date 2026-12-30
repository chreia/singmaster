module

public import Pascal.Products.Helpers
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Target windows and simultaneous helper families

The two lower indices can use different window lengths. The multiplier
chosen at a simulation prime is shared by all rows and all shifts.
-/

@[expose] public section

namespace Singmaster.Products

variable {n m t b M q p s : ℕ}

/-- All shifts in a window of length m+b of a left-half representation. -/
def targetRow (h : Left t n m) (hb : b ≤ m) (a : Fin (b + 1)) : Center t (m + b) :=
  Center.target h.1.2.2 (by omega) (a := a.val) (by omega) (by have := h.2; omega)

@[simp] theorem targetRow_x (h : Left t n m) (hb : b ≤ m) (a : Fin (b + 1)) :
    (targetRow h hb a).x = n + a.val := rfl

@[simp] theorem targetRow_v (h : Left t n m) (hb : b ≤ m) (a : Fin (b + 1)) :
    (targetRow h hb a).v = V t (m + b) (n + a.val) := rfl

theorem targetRow_x_le (h : Left t n m) (hb : b ≤ m) (a : Fin (b + 1)) :
    (targetRow h hb a).x ≤ n + b := by
  rw [targetRow_x]
  omega

theorem targetRow_v_le (h : Left t n m) (hb : b ≤ m) (a : Fin (b + 1)) :
    (targetRow h hb a).v ≤ (n + (m + b)) ^ b * m.factorial :=
  V_le_add h.1.2.2 (Nat.le_of_lt_succ a.isLt)

theorem targetRow_injective (h : Left t n m) (hb : b ≤ m) :
    Function.Injective (fun a => (targetRow h hb a).x) := by
  intro i j h_eq
  simp only [targetRow_x, Nat.add_left_cancel_iff] at h_eq
  exact Fin.ext h_eq

section Floor

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R] [FloorSemiring R]
variable {δ : R}

theorem extra_le (hδ : δ ≤ 1) (m : ℕ) : ⌊δ * m⌋₊ ≤ m :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ)

/-- The prescribed length m+⌊δm⌋. Only the upper restriction δ ≤ 1 is needed. -/
def floorTarget (h : Left t n m) (hδ : δ ≤ 1) (a : Fin (⌊δ * m⌋₊ + 1)) :
    Center t (m + ⌊δ * m⌋₊) :=
  targetRow h (extra_le hδ m) a

@[simp] theorem floorTarget_x (h : Left t n m) (hδ : δ ≤ 1) (a : Fin (⌊δ * m⌋₊ + 1)) :
    (floorTarget h hδ a).x = n + a.val := rfl

theorem floorTarget_v_le (h : Left t n m) (hδ : δ ≤ 1) (a : Fin (⌊δ * m⌋₊ + 1)) :
    (floorTarget h hδ a).v ≤ (n + (m + ⌊δ * m⌋₊)) ^ ⌊δ * m⌋₊ * m.factorial :=
  targetRow_v_le h (extra_le hδ m) a

end Floor

namespace Center

/-- A canonical choice for every target at a given modulus. -/
def lift (c : Center t M) (hM : 0 < M) (hq : 0 < q) (h : q.Coprime t) :
    Center (positiveLift q t) M :=
  c.helper hM hq (positiveLift_pos hq _) (positiveLift_coprime h)

theorem lift_spec (c : Center t M) (hM : 0 < M) (hq : 0 < q) (h : q.Coprime t) :
    let d := c.lift hM hq h
    M < d.x ∧ d.x ≤ M + q^2 ∧ d.v ≤ (M + q^2)^M ∧
      d.x ≡ c.x [MOD q] ∧ d.v ≡ c.v [MOD q] := by
  let d := c.lift hM hq h
  have hg := positiveLift_pos hq t
  have hcop := positiveLift_coprime h
  have hu : d.x ≤ M + q^2 := by
    rw [sq]
    exact (Xhat_le hq hg hcop M c.x).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left q (positiveLift_le hq t)) _)
  exact ⟨lt_Xhat hcop M c.x, hu, d.v_le.trans (Nat.pow_le_pow_left hu _),
    Xhat_modEq hq hg hcop M c.x,
    c.Vhat_modEq hM hq hg hcop (positiveLift_modEq q t)⟩

/-- This choice of multiplier depends on p, s and t alone. -/
def primeLift (c : Center t M) (hM : 0 < M) (hp : p.Prime) (ht : ¬ p ∣ t) (s : ℕ) :
    Center (positiveLift (p^s) t) M :=
  c.lift hM (Nat.pow_pos hp.pos) (hp.coprime_pow_of_not_dvd ht).symm

theorem primeLift_spec (c : Center t M) (hM : 0 < M) (hp : p.Prime) (ht : ¬ p ∣ t)
    (s : ℕ) :
    let d := c.primeLift hM hp ht s
    M < d.x ∧ d.x ≤ M + (p^s)^2 ∧ d.v ≤ (M + (p^s)^2)^M ∧
      d.x ≡ c.x [MOD p^s] ∧ d.v ≡ c.v [MOD p^s] :=
  c.lift_spec hM (Nat.pow_pos hp.pos) (hp.coprime_pow_of_not_dvd ht).symm

end Center

end Singmaster.Products
