module

public import Pascal.Packet.Product
public import Pascal.Packet.Sections

/-!
# One channel of the packet decoder

The central substitution intertwines translation with Witt addition.
The aperture excludes every high central monomial even after an
arbitrary test multiplier.
-/

@[expose] public section

namespace Singmaster.Packet

open MvPolynomial Singmaster.Graph
open Singmaster.Contact (carry map_carry)

variable {p N A D : ℕ} {K : Type*} [CommRing K]

/-- Insert a central polynomial in the z,w coordinates of the group. -/
noncomputable def central : MvPolynomial Bool K →+* Poly K :=
  eval₂Hom C fun b => X (if b then Coord.w else Coord.z)

@[simp] theorem central_C (r : K) : central (C r) = C r := eval₂Hom_C _ _ _

@[simp] theorem central_base : central (X false : MvPolynomial Bool K) = X Coord.z := by
  rw [central, eval₂Hom_X']; rfl

@[simp] theorem central_top : central (X true : MvPolynomial Bool K) = X Coord.w := by
  rw [central, eval₂Hom_X']; rfl

noncomputable def centralExp (e : Bool →₀ ℕ) : Exp :=
  Finsupp.single Coord.w (e true) + Finsupp.single Coord.z (e false)

@[simp] theorem centralExp_w (e : Bool →₀ ℕ) : centralExp e Coord.w = e true := by
  simp [centralExp]

@[simp] theorem centralExp_z (e : Bool →₀ ℕ) : centralExp e Coord.z = e false := by
  simp [centralExp]

theorem central_mono (e : Bool →₀ ℕ) :
    central (monomial e 1 : MvPolynomial Bool K) = monomial (centralExp e) 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_bool, map_one, one_mul,
    map_mul, map_pow, map_pow, central_top, central_base, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul]
  rfl

theorem central_total (p : ℕ) (e : Bool →₀ ℕ) :
    weight (total p) (centralExp e) = e false + p*e true := by
  simp [centralExp, weight, total, slots]

theorem central_bound (p : ℕ) (e : Bool →₀ ℕ) :
    Bound (total p) (e false + p*e true) (central (monomial e 1 : MvPolynomial Bool K)) := by
  rw [central_mono]
  intro i hi
  rw [Finset.mem_singleton.mp (support_monomial_subset hi), central_total]

variable [Fact p.Prime] [CharP K p]

theorem central_shift (a : W p K) (F : MvPolynomial Bool K) :
    pull (Upper.center a) (central F) = central (shiftOne a F) := by
  have he : (pull (Upper.center a)).comp central = central.comp (shiftOne a) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro b
      cases b <;>
        simp [left, coords, slots, Upper.center, unpack, W.add_hi, map_carry]
  exact DFunLike.congr_fun he F

theorem central_cancel (ν : Upper p K) (a : W p K) (F : MvPolynomial Bool K) :
    pull (Upper.center a * ν) (pull ν⁻¹ (central F)) = central (shiftOne a F) := by
  rw [← pull_mul, ← Upper.commute, inv_mul_cancel_left, central_shift]

/-- Evaluate the central argument at the relative group element, then multiply
by the test polynomial before applying the incoming functional. -/
noncomputable def test (ν : Upper p K) (M : Poly K) (v : Ambient p N → K) :
    MvPolynomial Bool K →ₗ[K] K where
  toFun F := pair v (M * pull ν⁻¹ (central F))
  map_add' F G := by simp [pair, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r F := by
    simp only [smul_eq_C_mul, map_mul, central_C, pull_C, RingHom.id_apply,
      smul_eq_mul]
    rw [mul_left_comm]
    simp only [pair, coeff_C_mul, Finset.mul_sum, mul_assoc]

theorem test_apply (ν : Upper p K) (M : Poly K) (v : Ambient p N → K)
    (F : MvPolynomial Bool K) : test ν M v F = pair v (M * pull ν⁻¹ (central F)) := rfl

theorem test_unshifted (M : Poly K) (v : Ambient p N → K) (F : MvPolynomial Bool K) :
    test 1 M v F = pair v (M * central F) := by rw [test_apply, inv_one, pull_one]

theorem test_one (ν : Upper p K) (r : Small p A) (v : Ambient p N → K) (h : A ≤ N) :
    test ν (monomial r.val 1) v 1 = v (widen h r) := by
  rw [test_apply, map_one central, map_one (pull ν⁻¹), mul_one]
  exact pair_mono _ (widen h r)

theorem test_high (M : Poly K) {v : Ambient p N → K} (hv : v ∈ packet N A 1)
    (e : Bool →₀ ℕ) (he : A < e false + p*e true) : test 1 M v (monomial e 1) = 0 := by
  rw [test_unshifted, central_mono, pair]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_mul_monomial']
  split
  next h =>
    have hl : e false ≤ j.val Coord.z := by simpa using h Coord.z
    have ht : e true ≤ j.val Coord.w := by simpa using h Coord.w
    have hi := ((he.trans_le (Nat.add_le_add hl (Nat.mul_le_mul_left p ht))).trans_le
      (central_le_early p j.val)).not_ge
    rw [packet_one_iff.mp hv j hi, mul_zero]
  next => rw [zero_mul]

theorem test_translate (ν : Upper p K) (a : W p K) (r : Small p A)
    (v : Ambient p N → K) (e : Bool →₀ ℕ) (hD : A+D ≤ N) (he : e false + p*e true ≤ D) :
    test ν (monomial r.val 1) v (monomial e 1) =
      test 1 (pull (Upper.center a * ν) (monomial r.val 1))
        (act N (Upper.center a * ν)⁻¹ v) (shiftOne a (monomial e 1)) := by
  have hm : Bound (total p) A (monomial r.val (1 : K)) := by
    intro j hj
    rw [Finset.mem_singleton.mp (support_monomial_subset hj)]
    exact r.property
  have hb := pull_bound ν⁻¹ ((central_bound p e).weaken he)
  have h := pair_act (Upper.center a * ν) (act N (Upper.center a * ν)⁻¹ v)
    ((hm.times hb).weaken hD)
  rw [← act_mul, mul_inv_cancel, act_one, map_mul, central_cancel] at h
  rw [test_apply, test_unshifted]
  exact h

theorem test_matrix (ν : Upper p K) (M : Poly K) (v : Ambient p N → K)
    (F : MvPolynomial Bool K) :
    test ν M v F = ∑ j : Ambient p N, test ν M (Pi.single j (1 : K)) F * v j := by
  simp [test_apply, pair, Pi.single_apply, mul_ite]

end Singmaster.Packet

