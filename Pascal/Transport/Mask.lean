module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Ring

/-!
# Integer masks for two steps

The coordinates are the entries in positions (1,2), (2,3), (1,3) of an
upper unitriangular matrix. A horizontal move has direction false for
the first position and true for the second.
-/

@[expose] public section

namespace Singmaster.Transport

@[ext] structure Mask where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace Mask

instance : One Mask := ⟨⟨0,0,0⟩⟩
instance : Mul Mask := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x*b.y⟩⟩
instance : Inv Mask := ⟨fun a => ⟨-a.x, -a.y, a.x*a.y - a.z⟩⟩

@[simp] theorem one_x : (1 : Mask).x = 0 := rfl
@[simp] theorem one_y : (1 : Mask).y = 0 := rfl
@[simp] theorem one_z : (1 : Mask).z = 0 := rfl

@[simp] theorem mul_x (a b : Mask) : (a*b).x = a.x+b.x := rfl
@[simp] theorem mul_y (a b : Mask) : (a*b).y = a.y+b.y := rfl
@[simp] theorem mul_z (a b : Mask) : (a*b).z = a.z+b.z+a.x*b.y := rfl

@[simp] theorem inv_x (a : Mask) : a⁻¹.x = -a.x := rfl
@[simp] theorem inv_y (a : Mask) : a⁻¹.y = -a.y := rfl
@[simp] theorem inv_z (a : Mask) : a⁻¹.z = a.x*a.y-a.z := rfl

instance : Group Mask where
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

def central (z : ℤ) : Mask := ⟨0,0,z⟩

def axis : Bool → ℤ → Mask
  | false, t => ⟨t,0,0⟩
  | true, t => ⟨0,t,0⟩

@[simp] theorem central_zero : central 0 = 1 := rfl
@[simp] theorem central_x (t : ℤ) : (central t).x = 0 := rfl
@[simp] theorem central_y (t : ℤ) : (central t).y = 0 := rfl
@[simp] theorem central_z (t : ℤ) : (central t).z = t := rfl

theorem central_comm (t : ℤ) (g : Mask) : central t * g = g * central t := by
  ext <;> simp [add_comm]

theorem central_add (t u : ℤ) : central (t+u) = central t * central u := by
  ext <;> simp

@[simp] theorem central_neg (t : ℤ) : central (-t) = (central t)⁻¹ := by
  ext <;> simp

@[simp] theorem axis_zero (b : Bool) : axis b 0 = 1 := by cases b <;> rfl
@[simp] theorem axis_neg (b : Bool) (t : ℤ) : axis b (-t) = (axis b t)⁻¹ := by
  cases b <;> ext <;> simp [axis]

theorem axis_add (b : Bool) (t u : ℤ) : axis b (t+u) = axis b t * axis b u := by
  cases b <;> ext <;> simp [axis]

theorem axis_comm (b : Bool) (t u : ℤ) : axis b t * axis b u = axis b u * axis b t := by
  rw [← axis_add, add_comm, axis_add]

theorem commutator (t u : ℤ) :
    axis false t * axis true u * axis false (-t) * axis true (-u) = central (t*u) := by
  ext <;> simp [axis]

theorem ordered (g : Mask) : axis true g.y * axis false g.x * central g.z = g := by
  ext <;> simp [axis]

theorem conj_first (g : Mask) (t : ℤ) :
    g * axis false t * g⁻¹ = ⟨t, 0, -(t*g.y)⟩ := by
  ext <;> simp [axis]; ring

theorem conj_second (g : Mask) (t : ℤ) :
    g * axis true t * g⁻¹ = ⟨0, t, g.x*t⟩ := by
  ext <;> simp [axis]; ring

/-- A separate central bound is useful for conjugated interpolation offsets. -/
def Fits (d e : ℕ) (g : Mask) : Prop :=
  g.x.natAbs ≤ d ∧ g.y.natAbs ≤ d ∧ g.z.natAbs ≤ e

def Bounded (m : ℕ) (g : Mask) : Prop := Fits m (m*m) g

variable {g h : Mask} {a b c d : ℕ}

theorem Fits.mono (hg : Fits a b g) (ha : a ≤ c) (hb : b ≤ d) :
    Fits c d g := ⟨hg.1.trans ha, hg.2.1.trans ha, hg.2.2.trans hb⟩

theorem Bounded.mono (hg : Bounded a g) (ha : a ≤ b) : Bounded b g :=
  Fits.mono hg ha (Nat.mul_le_mul ha ha)

theorem Fits.mul (hg : Fits a b g) (hh : Fits c d h) : Fits (a+c) (b+d+a*c) (g*h) := by
  refine ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add hg.1 hh.1),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add hg.2.1 hh.2.1), ?_⟩
  rw [mul_z]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul]
  exact Nat.add_le_add ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hg.2.2 hh.2.2))
    (Nat.mul_le_mul hg.1 hh.2.1)

theorem Bounded.mul (hg : Bounded a g) (hh : Bounded b h) : Bounded (a+b) (g*h) := by
  apply (Fits.mul hg hh).mono le_rfl
  rw [show (a+b)*(a+b) = a*a+b*b+a*b+a*b by ring]
  exact Nat.le_add_right _ _

theorem Bounded.inv (hg : Bounded a g) : Bounded (2*a) g⁻¹ := by
  unfold Bounded Fits at hg ⊢
  simp only [inv_x, inv_y, inv_z, Int.natAbs_neg]
  refine ⟨by omega, by omega, (Int.natAbs_sub_le _ _).trans ?_⟩
  rw [Int.natAbs_mul, show 2*a*(2*a) = 4*(a*a) by ring]
  exact (Nat.add_le_add (Nat.mul_le_mul hg.1 hg.2.1) hg.2.2).trans (by omega)

theorem bounded_one (m : ℕ) : Bounded m 1 := by simp [Bounded, Fits]

theorem bounded_axis (b : Bool) {t : ℤ} (ht : t.natAbs ≤ a) : Bounded a (axis b t) := by
  cases b <;> simp [Bounded, Fits, axis, ht]

theorem Bounded.conj (hg : Bounded a g) (b : Bool) {t : ℤ} (ht : t.natAbs ≤ d) :
    Fits d (a*d) (g * axis b t * g⁻¹) := by
  cases b
  · rw [conj_first]
    exact ⟨ht, Nat.zero_le _, by
      simp only [Int.natAbs_neg, Int.natAbs_mul]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul hg.2.1 ht⟩
  · rw [conj_second]
    exact ⟨Nat.zero_le _, ht, by
      simp only [Int.natAbs_mul]
      exact Nat.mul_le_mul hg.1 ht⟩

end Mask
end Singmaster.Transport
