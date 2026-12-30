module

public import Pascal.Packet.Group

/-!
# Weighted coordinates on the group

All slots count for the ambient bound. Only the three base slots and
the central positive slot count for the packet aperture. A third weight
orders monomials for the common projection.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Graph MvPolynomial

inductive Coord | x | y | z | u | v | w deriving DecidableEq

open Coord

instance : Fintype Coord where
  elems := {x,y,z,u,v,w}
  complete := by intro i; cases i <;> simp

theorem coord_univ : (Finset.univ : Finset Coord) = {x,y,z,u,v,w} := rfl

abbrev Exp := Coord →₀ ℕ
abbrev Poly (K : Type*) [CommRing K] := MvPolynomial Coord K

def slots {K : Type*} (a b c d e f : K) : Coord → K
  | x => a
  | y => b
  | z => c
  | u => d
  | v => e
  | w => f

def total (p : ℕ) := slots 1 1 1 p p p
def early (p : ℕ) := slots 1 1 1 0 0 p
def order (p : ℕ) := slots 1 1 2 p p (2*p)

def weight (θ : Coord → ℕ) (i : Exp) : ℕ :=
  θ x*i x + (θ y*i y + (θ z*i z + (θ u*i u + (θ v*i v + θ w*i w))))

theorem weight_index (θ : Coord → ℕ) (i : Exp) : weight θ i = Contact.indexWeight θ i := by
  rw [Contact.indexWeight, Finsupp.sum_fintype _ _ (by simp), coord_univ]
  simp [weight]

theorem weight_add (θ : Coord → ℕ) (i j : Exp) :
    weight θ (i+j) = weight θ i + weight θ j := by
  simp only [weight, Finsupp.add_apply, Nat.mul_add]
  omega

@[simp] theorem weight_zero (θ : Coord → ℕ) : weight θ 0 = 0 := by simp [weight]

@[simp] theorem weight_single (θ : Coord → ℕ) (s : Coord) :
    weight θ (Finsupp.single s 1) = θ s := by
  rw [weight_index, Contact.indexWeight, Finsupp.sum_single_index (by simp), Nat.mul_one]

theorem early_le_total (p : ℕ) (i : Exp) : weight (early p) i ≤ weight (total p) i := by
  simp only [weight, early, total, slots, Nat.zero_mul]
  omega

theorem central_le_early (p : ℕ) (i : Exp) : i z + p*i w ≤ weight (early p) i := by
  simp only [weight, early, slots, Nat.zero_mul, Nat.one_mul]
  omega

variable {p : ℕ} {K R : Type*}

def coords (g : Upper p K) : Coord → K := slots g.x.lo g.y.lo g.z.lo g.x.hi g.y.hi g.z.hi

def unpack (p : ℕ) (a : Coord → K) : Upper p K :=
  ⟨⟨a x, a u⟩, ⟨a y, a v⟩, ⟨a z, a w⟩⟩

@[simp] theorem unpack_coords (g : Upper p K) : unpack p (coords g) = g := rfl

@[simp] theorem coords_unpack (p : ℕ) (a : Coord → K) : coords (unpack p a) = a := by
  funext s
  cases s <;> rfl

variable [CommRing K] [CommRing R]

theorem monomial_eval (φ : K →+* R) (a : Coord → R) (i : Exp) (r : K) :
    eval₂Hom φ a (monomial i r) =
      φ r * (a x ^ i x * (a y ^ i y * (a z ^ i z *
        (a u ^ i u * (a v ^ i v * a w ^ i w))))) := by
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), coord_univ]
  simp

variable [Fact p.Prime] [CharP K p] [CharP R p]

theorem coords_map (g : Upper p K) (φ : K →+* R) :
    coords (g.map φ) = φ ∘ coords g := by
  funext s
  cases s <;> rfl

theorem unpack_map (a : Coord → K) (φ : K →+* R) :
    (unpack p a).map φ = unpack p (φ ∘ a) := rfl

/-- The six polynomials giving left multiplication by g. -/
noncomputable def left (g : Upper p K) : Coord → Poly K :=
  coords (g.map C * unpack p X)

/-- Substitution of the coordinates of gX. -/
noncomputable def pull (g : Upper p K) : Poly K →+* Poly K := eval₂Hom C (left g)

@[simp] theorem pull_X (g : Upper p K) (s : Coord) : pull g (X s) = left g s :=
  eval₂Hom_X' _ _ _

@[simp] theorem pull_C (g : Upper p K) (r : K) : pull g (C r) = C r := eval₂Hom_C _ _ _

@[simp] theorem pull_one (F : Poly K) : pull (1 : Upper p K) F = F := by
  have h : pull (1 : Upper p K) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · exact pull_C _
    · intro s
      simp [left]
  exact DFunLike.congr_fun h F

theorem pull_mul (g h : Upper p K) (F : Poly K) :
    pull (g*h) F = pull h (pull g F) := by
  have he : pull (g*h) = (pull h).comp (pull g) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro s
      rw [RingHom.comp_apply, pull_X, pull_X]
      change left (g*h) s = ((pull h) ∘ left g) s
      have hc : (pull h).comp C = C := RingHom.ext (pull_C h)
      have hx : pull h ∘ X = left h := funext (pull_X h)
      simp only [left, ← coords_map, Upper.map_mul, Upper.map_map, hc, unpack_map,
        hx, unpack_coords, mul_assoc]
  exact DFunLike.congr_fun he F

theorem pull_map (g : Upper p K) (φ : K →+* R) (F : Poly K) :
    MvPolynomial.map φ (pull g F) = pull (g.map φ) (MvPolynomial.map φ F) := by
  have he : (MvPolynomial.map φ).comp (pull g) =
      (pull (g.map φ)).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro s
      rw [RingHom.comp_apply, RingHom.comp_apply, pull_X, map_X, pull_X]
      change ((MvPolynomial.map φ) ∘ left g) s = left _ s
      have hc : (MvPolynomial.map φ : Poly K →+* Poly R).comp C = C.comp φ :=
        RingHom.ext (map_C φ)
      have hx : (MvPolynomial.map φ : Poly K →+* Poly R) ∘ X = X := funext (map_X φ)
      simp only [left, ← coords_map, Upper.map_mul, Upper.map_map, hc, unpack_map, hx]
  exact DFunLike.congr_fun he F

end Singmaster.Packet

