module

public import Pascal.Products.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Positive representatives of the same graph modulo q

A single lift of the common multiplier works for every row. The new
upper endpoint is a multiple of that lift, so the new quotient is an
integer. Coprimality gives the congruence of the two quotients.
-/

@[expose] public section

namespace Singmaster.Products

variable {q g t x y M : ℕ}

/-- The positive representative in the interval [1, q]. -/
def positiveLift (q t : ℕ) : ℕ := if t % q = 0 then q else t % q

theorem positiveLift_pos (hq : 0 < q) (t : ℕ) : 0 < positiveLift q t := by
  unfold positiveLift
  split
  · exact hq
  · exact Nat.pos_of_ne_zero ‹_›

theorem positiveLift_le (hq : 0 < q) (t : ℕ) : positiveLift q t ≤ q := by
  unfold positiveLift
  split
  · exact le_rfl
  · exact (Nat.mod_lt t hq).le

theorem positiveLift_modEq (q t : ℕ) : positiveLift q t ≡ t [MOD q] := by
  unfold positiveLift
  split
  next h => exact Nat.modulus_modEq_zero.trans (Nat.modEq_zero_iff_dvd.mpr
    (Nat.dvd_of_mod_eq_zero h)).symm
  next => exact Nat.mod_modEq _ _

theorem positiveLift_coprime (h : q.Coprime t) : q.Coprime (positiveLift q t) := by
  apply Nat.Coprime.symm
  exact (positiveLift_modEq q t).gcd_eq.trans h.symm

/-- A representative of x in the interval (M, M + q]. -/
def liftAbove (q M x : ℕ) : ℕ := M + 1 + (x + q * (M + 1) - (M + 1)) % q

theorem lt_liftAbove (q M x : ℕ) : M < liftAbove q M x := by
  unfold liftAbove
  omega

theorem liftAbove_le (hq : 0 < q) (M x : ℕ) : liftAbove q M x ≤ M + q := by
  unfold liftAbove
  have := Nat.mod_lt (x + q * (M + 1) - (M + 1)) hq
  omega

theorem liftAbove_modEq (hq : 0 < q) (M x : ℕ) : liftAbove q M x ≡ x [MOD q] := by
  have h : M + 1 ≤ x + q * (M + 1) := by
    have := Nat.mul_le_mul_right (M + 1) (show 1 ≤ q from hq)
    omega
  unfold liftAbove
  refine ((Nat.mod_modEq _ _).add_left (M + 1)).trans ?_
  rw [Nat.add_sub_of_le h, Nat.add_comm x]
  exact Nat.ModEq.modulus_mul_add

/-- The upper endpoint of a helper, chosen by the Chinese remainder theorem. -/
def Xhat (h : q.Coprime g) (M x : ℕ) : ℕ :=
  liftAbove (q*g) M (Nat.chineseRemainder h x 0).val

theorem lt_Xhat (h : q.Coprime g) (M x : ℕ) : M < Xhat h M x :=
  lt_liftAbove _ _ _

theorem Xhat_le (hq : 0 < q) (hg : 0 < g) (h : q.Coprime g) (M x : ℕ) :
    Xhat h M x ≤ M + q*g :=
  liftAbove_le (Nat.mul_pos hq hg) _ _

theorem Xhat_modEq (hq : 0 < q) (hg : 0 < g) (h : q.Coprime g) (M x : ℕ) :
    Xhat h M x ≡ x [MOD q] := by
  have he := liftAbove_modEq (Nat.mul_pos hq hg) M (Nat.chineseRemainder h x 0).val
  exact (he.of_dvd (dvd_mul_right _ _)).trans (Nat.chineseRemainder h x 0).prop.1

theorem dvd_Xhat (hq : 0 < q) (hg : 0 < g) (h : q.Coprime g) (M x : ℕ) :
    g ∣ Xhat h M x := by
  have he := liftAbove_modEq (Nat.mul_pos hq hg) M (Nat.chineseRemainder h x 0).val
  exact Nat.modEq_zero_iff_dvd.mp
    ((he.of_dvd (dvd_mul_left _ _)).trans (Nat.chineseRemainder h x 0).prop.2)

theorem dvd_descFactorial (hM : 0 < M) (hd : g ∣ x) : g ∣ x.descFactorial M := by
  rw [← Nat.descFactorial_mul_descFactorial (n := x) (k := 1) (m := M) hM,
    Nat.descFactorial_one]
  exact dvd_mul_of_dvd_right hd _

theorem descFactorial_modEq (hx : M ≤ x) (hy : M ≤ y) (h : x ≡ y [MOD q]) :
    x.descFactorial M ≡ y.descFactorial M [MOD q] := by
  induction M with
  | zero => simp only [Nat.descFactorial_zero, Nat.ModEq.rfl]
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact (h.sub_right (show k ≤ x by omega) (by omega)).mul (ih (by omega) (by omega))

/-- The quotient at the chosen endpoint. -/
def Vhat (h : q.Coprime g) (M x : ℕ) : ℕ := V g M (Xhat h M x)

namespace Center

/-- A positive integer center for a prescribed lift g of the common multiplier. -/
def helper (c : Center t M) (hM : 0 < M) (hq : 0 < q) (hg : 0 < g)
    (h : q.Coprime g) : Center g M where
  x := Xhat h M c.x
  v := Vhat h M c.x
  le_x := (lt_Xhat _ _ _).le
  pos := V_pos (lt_Xhat _ _ _).le (dvd_descFactorial hM (dvd_Xhat hq hg h _ _))
  graph := V_graph (dvd_descFactorial hM (dvd_Xhat hq hg h _ _))

theorem quotient_modEq (c : Center t M) (d : Center g M)
    (h : q.Coprime g) (hgt : g ≡ t [MOD q]) (hx : d.x ≡ c.x [MOD q]) :
    d.v ≡ c.v [MOD q] := by
  apply Nat.ModEq.cancel_left_of_coprime h
  rw [← d.graph]
  have he := descFactorial_modEq d.le_x c.le_x hx
  rw [c.graph] at he
  exact he.trans (hgt.symm.mul_right _)

theorem Vhat_modEq (c : Center t M) (hM : 0 < M) (hq : 0 < q) (hg : 0 < g)
    (h : q.Coprime g) (hgt : g ≡ t [MOD q]) :
    Vhat h M c.x ≡ c.v [MOD q] :=
  c.quotient_modEq (c.helper hM hq hg h) h hgt (Xhat_modEq hq hg h M c.x)

theorem v_le (c : Center g M) : c.v ≤ c.x ^ M := by
  have hp : 0 < g := Nat.pos_of_mul_pos_right
    (c.graph ▸ (Nat.descFactorial_pos.mpr c.le_x) : 0 < g * c.v)
  calc
    _ ≤ g * c.v := Nat.le_mul_of_pos_left _ hp
    _ = c.x.descFactorial M := c.graph.symm
    _ ≤ _ := Nat.descFactorial_le_pow _ _

/-- The bounds and congruences needed at a simulation modulus. -/
theorem exists_helper (c : Center t M) (hM : 0 < M) (hq : 0 < q) (hg : 0 < g)
    (h : q.Coprime g) (hgt : g ≡ t [MOD q]) :
    ∃ d : Center g M, M < d.x ∧ d.x ≤ M + q*g ∧ d.v ≤ (M + q*g) ^ M ∧
      d.x ≡ c.x [MOD q] ∧ d.v ≡ c.v [MOD q] := by
  let d := c.helper hM hq hg h
  have ha : d.x ≤ M + q*g := Xhat_le hq hg h M c.x
  exact ⟨d, lt_Xhat _ _ _, ha, d.v_le.trans (Nat.pow_le_pow_left ha _),
    Xhat_modEq hq hg h M c.x, c.Vhat_modEq hM hq hg h hgt⟩

end Center

/-- Both helper rows use a single positive representative of t. -/
theorem exists_helpers {N : ℕ} (c : Center t M) (d : Center t N)
    (hM : 0 < M) (hN : 0 < N) (hq : 0 < q) (h : q.Coprime t) :
    ∃ g, 0 < g ∧ g ≤ q ∧ g ≡ t [MOD q] ∧ q.Coprime g ∧
      ∃ u : Center g M, ∃ w : Center g N,
        (M < u.x ∧ u.x ≤ M + q*g ∧ u.v ≤ (M + q*g) ^ M) ∧
        (N < w.x ∧ w.x ≤ N + q*g ∧ w.v ≤ (N + q*g) ^ N) ∧
        u.x ≡ c.x [MOD q] ∧ w.x ≡ d.x [MOD q] ∧
        u.v ≡ c.v [MOD q] ∧ w.v ≡ d.v [MOD q] := by
  have hg := positiveLift_pos hq t
  have hcop := positiveLift_coprime h
  have hgt := positiveLift_modEq q t
  obtain ⟨u, hu, hu', huv, hux, hue⟩ := c.exists_helper hM hq hg hcop hgt
  obtain ⟨w, hw, hw', hwv, hwx, hwe⟩ := d.exists_helper hN hq hg hcop hgt
  exact ⟨_, hg, positiveLift_le hq t, hgt, hcop, u, w, ⟨hu, hu', huv⟩,
    ⟨hw, hw', hwv⟩, hux, hwx, hue, hwe⟩

end Singmaster.Products
