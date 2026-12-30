module

public import Pascal.Graph.Witt

/-!
# The unitriangular group on two Witt slots

The three entries above the diagonal are ordered (12, 23, 13). An axis
selects one of the first two entries. Left translation will act on
coefficient functionals of polynomials on the full group.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Graph

/-- The entries above the diagonal of a unitriangular matrix. -/
@[ext] structure Upper (p : ℕ) (K : Type*) where
  x : W p K
  y : W p K
  z : W p K

variable {p : ℕ} {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]

namespace Upper

instance : One (Upper p K) := ⟨⟨0, 0, 0⟩⟩

instance : Mul (Upper p K) where
  mul g h := ⟨g.x+h.x, g.y+h.y, g.z+h.z+g.x*h.y⟩

instance : Inv (Upper p K) where
  inv g := ⟨-g.x, -g.y, -(g.z) + g.x*g.y⟩

@[simp] theorem one_x : (1 : Upper p K).x = 0 := rfl
@[simp] theorem one_y : (1 : Upper p K).y = 0 := rfl
@[simp] theorem one_z : (1 : Upper p K).z = 0 := rfl

@[simp] theorem mul_x (g h : Upper p K) : (g*h).x = g.x + h.x := rfl
@[simp] theorem mul_y (g h : Upper p K) : (g*h).y = g.y + h.y := rfl
@[simp] theorem mul_z (g h : Upper p K) : (g*h).z = g.z + h.z + g.x * h.y := rfl

/-- An elementary matrix, with false indicating the (12) entry. -/
def axis (i : Bool) (a : W p K) : Upper p K :=
  if i then ⟨0,a,0⟩ else ⟨a,0,0⟩

/-- A central elementary matrix. -/
def center (a : W p K) : Upper p K := ⟨0,0,a⟩

variable [Fact p.Prime] [CharP K p]

instance : Group (Upper p K) where
  one_mul g := by apply Upper.ext <;> simp
  mul_one g := by apply Upper.ext <;> simp
  mul_assoc g h i := by apply Upper.ext <;> simp only [mul_x, mul_y, mul_z] <;> ring
  inv_mul_cancel g := by
    apply Upper.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change (-g.z + g.x * g.y) + g.z + (-g.x) * g.y = 0
      ring

@[simp] theorem axis_add (i : Bool) (a b : W p K) :
    axis i (a+b) = axis i a * axis i b := by
  cases i <;> apply Upper.ext <;> simp [axis]

@[simp] theorem center_mul (a b : W p K) : center a * center b = center (a+b) := by
  apply Upper.ext <;> simp [center]

theorem commute (g : Upper p K) (a : W p K) : g * center a = center a * g := by
  apply Upper.ext <;> simp [center, add_comm]

@[simp] theorem conjugate (g h : Upper p K) (a : W p K) :
    (g⁻¹ * (center a * g * h)).z = a + h.z := by
  rw [← commute, mul_assoc, inv_mul_cancel_left]
  simp [center]

variable [CharP R p]

def map (g : Upper p K) (φ : K →+* R) : Upper p R :=
  ⟨W.map φ g.x, W.map φ g.y, W.map φ g.z⟩

@[simp] theorem map_x (g : Upper p K) (φ : K →+* R) : (g.map φ).x = W.map φ g.x := rfl
@[simp] theorem map_y (g : Upper p K) (φ : K →+* R) : (g.map φ).y = W.map φ g.y := rfl
@[simp] theorem map_z (g : Upper p K) (φ : K →+* R) : (g.map φ).z = W.map φ g.z := rfl

@[simp] theorem map_one (φ : K →+* R) : (1 : Upper p K).map φ = 1 := by
  apply Upper.ext <;> simp

@[simp] theorem map_mul (g h : Upper p K) (φ : K →+* R) :
    (g*h).map φ = g.map φ * h.map φ := by apply Upper.ext <;> simp

@[simp] theorem map_axis (i : Bool) (a : W p K) (φ : K →+* R) :
    (axis i a).map φ = axis i (W.map φ a) := by
  cases i <;> apply Upper.ext <;> simp [axis]

theorem map_map [CharP S p] (g : Upper p K) (φ : K →+* R) (ψ : R →+* S) :
    (g.map φ).map ψ = g.map (ψ.comp φ) := rfl

end Upper

end Singmaster.Packet

