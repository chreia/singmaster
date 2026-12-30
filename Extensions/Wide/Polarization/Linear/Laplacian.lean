module

public import Wide.Polarization.Linear.Operators

/-!
# Relations among products of linear forms

The first Laplacian splits into the image of the adjoint and the elementary
skew relations. Its invertibility in one degree implies generation of all
relations in that degree, over any field.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

abbrev System (ι σ : Type) (q : ℕ) (K : Type) := ι → Vec σ q K

variable {ι σ : Type} [Fintype ι] [Fintype σ] (q : ℕ) (K : Type) [CommRing K]
  (A : σ → ι → ℤ)

def combine : System ι σ q K →ₗ[K] Vec σ q K :=
  ∑ i, (inc q K A i).comp (LinearMap.proj i)

def adj : Vec σ q K →ₗ[K] System ι σ q K :=
  LinearMap.pi (dec q K A)

def skew : System ι σ q K →ₗ[K] System ι σ q K :=
  LinearMap.pi fun i => ∑ j, (inc q K A j).comp
    ((dec q K A j).comp (LinearMap.proj i) - (dec q K A i).comp (LinearMap.proj j))

/-- The Laplacian for the first two relation maps. -/
def lap : System ι σ q K →ₗ[K] System ι σ q K :=
  (adj q K A).comp (combine q K A) + skew q K A

def piece (n : ℕ) : System ι σ q K →ₗ[K] System ι σ q K :=
  LinearMap.pi fun i => (cut q K n).comp (LinearMap.proj i)

/-- The Laplacian on degree n and the identity on the other degrees. -/
def stable (n : ℕ) : System ι σ q K →ₗ[K] System ι σ q K :=
  (lap q K A).comp (piece q K n) + (LinearMap.id - piece q K n)

variable {q K}

theorem combine_apply (u : System ι σ q K) :
    combine q K A u = ∑ i, inc q K A i (u i) := by
  simp [combine, LinearMap.sum_apply]

omit [Fintype ι] in
theorem adj_apply (v : Vec σ q K) (i : ι) : adj q K A v i = dec q K A i v := rfl

theorem skew_apply (u : System ι σ q K) (i : ι) :
    skew q K A u i = ∑ j, inc q K A j (dec q K A j (u i) - dec q K A i (u j)) := by
  simp [skew, LinearMap.sum_apply]

theorem lap_apply (u : System ι σ q K) :
    lap q K A u = adj q K A (combine q K A u) + skew q K A u := rfl

omit [Fintype ι] [Fintype σ] in
@[simp] theorem piece_apply (n : ℕ) (u : System ι σ q K) (i : ι) :
    piece q K n u i = cut q K n (u i) := rfl

theorem stable_apply (n : ℕ) (u : System ι σ q K) :
    stable q K A n u = lap q K A (piece q K n u) + (u - piece q K n u) := rfl

omit [Fintype ι] [Fintype σ] in
@[simp] theorem piece_piece (n : ℕ) (u : System ι σ q K) :
    piece q K n (piece q K n u) = piece q K n u := by funext i; simp

theorem combine_skew (u : System ι σ q K) :
    combine q K A (skew q K A u) = 0 := by
  simp only [combine_apply, skew_apply, map_sub, map_sum, sum_sub_distrib]
  rw [sub_eq_zero, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => inc_comm _ _ _ _

theorem skew_adj (u : Vec σ q K) : skew q K A (adj q K A u) = 0 := by
  funext i
  simp [skew_apply, adj_apply, dec_comm A i]

theorem skew_piece (n : ℕ) (u : System ι σ q K) :
    piece q K n (skew q K A u) = skew q K A (piece q K n u) := by
  funext i
  simp only [piece_apply, skew_apply, map_sum, map_sub, cut_inc_dec]

omit [Fintype ι] in
theorem adj_cut (n : ℕ) (u : Vec σ q K) :
    piece q K n (adj q K A u) = adj q K A (cut q K (n+1) u) := by
  funext i
  simp only [piece_apply, adj_apply, cut_dec]

theorem cut_combine (n : ℕ) (u : System ι σ q K) :
    cut q K (n+1) (combine q K A u) = combine q K A (piece q K n u) := by
  simp only [combine_apply, map_sum, cut_inc, piece_apply]

theorem lap_piece (n : ℕ) (u : System ι σ q K) :
    piece q K n (lap q K A u) = lap q K A (piece q K n u) := by
  rw [lap_apply, map_add, adj_cut, cut_combine, skew_piece, lap_apply]

theorem lap_diagonal (u : System ι σ q K) (i : ι) :
    lap q K A u i = (∑ j, inc q K A j (dec q K A j (u i))) +
      ∑ j, (dec q K A i (inc q K A j (u j)) - inc q K A j (dec q K A i (u j))) := by
  rw [lap_apply, Pi.add_apply, adj_apply]
  simp only [combine_apply, map_sum, skew_apply,
    map_sub, sum_sub_distrib]
  abel

theorem piece_stable (n : ℕ) (u : System ι σ q K) :
    piece q K n (stable q K A n u) = lap q K A (piece q K n u) := by
  rw [stable_apply, map_add, map_sub, lap_piece, piece_piece, sub_self, add_zero]

theorem stable_injective_of (n : ℕ)
    (h : ∀ u : System ι σ q K, piece q K n u = u → lap q K A u = 0 → u = 0) :
    Function.Injective (stable q K A n) := by
  intro u v heq
  have hz : stable q K A n (u-v) = 0 := by rw [map_sub, heq, sub_self]
  have hp := h (piece q K n (u-v)) (piece_piece _ _)
    (by rw [← piece_stable, hz, map_zero])
  simpa [stable_apply, hp, sub_eq_zero] using hz

section Field

variable {F : Type} [Field F]

/-- The elementary skew relations generate the kernel in the selected degree. -/
theorem skew_generates (n : ℕ) (hinj : Function.Injective (stable q F A n))
    (u : System ι σ q F) (hu : combine q F A (piece q F n u) = 0) :
    ∃ v, piece q F n u = skew q F A (piece q F n v) := by
  obtain ⟨v, rfl⟩ := (LinearMap.surjective_of_injective hinj) u
  rw [piece_stable] at hu ⊢
  rw [lap_apply, map_add, combine_skew, add_zero] at hu
  have hadj : adj q F A (combine q F A (piece q F n v)) = 0 := by
    apply hinj
    rw [map_zero, stable_apply, adj_cut, cut_combine, piece_piece, sub_self, add_zero,
      lap_apply, hu, map_zero, skew_adj, add_zero]
  exact ⟨v, by rw [lap_apply, hadj, zero_add]⟩

end Field

end Singmaster.Polarization.Linear
