module

public import Pascal.Products.WordMatrices
public import Pascal.Rectangle.Tags

/-!
# Integer coefficient estimates for the ordinary rectangle

Each of the three multiplications introduces at most one choice of a
Taylor index. The full denominator of the second probe survives all
three operations.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial Rectangle

variable {J L k u C D a t M N e x y : ℕ}

theorem antidiagonal_degree (j : Jet J) {s : Exp4 × Exp4}
    (hs : s ∈ Finset.antidiagonal j.val) : s.1.degree ≤ J ∧ s.2.degree ≤ J := by
  have h := j.property
  rw [← Finset.mem_antidiagonal.mp hs, map_add] at h
  omega

theorem antidiagonal_count (j : Jet J) :
    (Finset.antidiagonal j.val).card ≤ Nat.card (Jet J) := by
  let f : ↥(Finset.antidiagonal j.val) → Jet J :=
    fun s => ⟨s.1.1, (antidiagonal_degree j s.2).1⟩
  have hf : Function.Injective f := by
    intro r s h
    have h₁ : r.1.1 = s.1.1 := congrArg Subtype.val h
    have h₂ := (Finset.mem_antidiagonal.mp r.2).trans (Finset.mem_antidiagonal.mp s.2).symm
    rw [h₁] at h₂
    exact Subtype.ext (Prod.ext h₁ (add_left_cancel h₂))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hf

def TaylorBound (J A : ℕ) (F : Poly ℤ) : Prop :=
  ∀ j : Jet J, (F.coeff j.val).natAbs ≤ A

theorem TaylorBound.mul {A B : ℕ} {F G : Poly ℤ}
    (hF : TaylorBound J A F) (hG : TaylorBound J B G) :
    TaylorBound J (Nat.card (Jet J)*(A*B)) (F*G) := by
  intro j
  rw [coeff_mul]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _s ∈ Finset.antidiagonal j.val, A*B := by
      apply Finset.sum_le_sum
      intro s hs
      rw [Int.natAbs_mul]
      obtain ⟨h₁,h₂⟩ := antidiagonal_degree j hs
      exact Nat.mul_le_mul (hF ⟨s.1,h₁⟩) (hG ⟨s.2,h₂⟩)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (antidiagonal_count j)

def TaylorDiv (J : ℕ) (d : ℤ) (F : Poly ℤ) : Prop :=
  ∀ j : Jet J, d ∣ F.coeff j.val

theorem TaylorDiv.mul_left {d : ℤ} {G : Poly ℤ} (hG : TaylorDiv J d G) (F : Poly ℤ) :
    TaylorDiv J d (F*G) := by
  intro j
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro s hs
  exact dvd_mul_of_dvd_right (hG ⟨s.2,(antidiagonal_degree j hs).2⟩) _

noncomputable def taylorCost (J : ℕ) : ℕ := Nat.card (Jet J)^3

theorem taylorCost_pos (J : ℕ) : 0 < taylorCost J := by
  have h : Nonempty (Jet J) := ⟨zeroJet J⟩
  exact Nat.pow_pos Nat.card_pos

theorem integral_height {ι κ Λ : Type*} {z : Λ → Fin 4 → ℤ}
    {F : ι → Poly ℤ} {T : κ → Poly ℤ} {A B : ℕ}
    (hF : ∀ i a, (raw z F J i a).natAbs ≤ A)
    (hT : ∀ i d, (raw z T J i d).natAbs ≤ B)
    (l : Λ) (j : Jet J) (a b c : ι) (d : κ) :
    (integral z F T J l j a b c d).natAbs ≤ taylorCost J * (A^3 * B) := by
  have hE (x : ι) : TaylorBound J A (shift (z l) (F x)) := fun j => hF (l,j) x
  have hS : TaylorBound J B (shift (z l) (T d)) := fun j => hT (l,j) d
  unfold integral
  rw [map_mul, map_mul, map_mul]
  exact (((hE a).mul (hE b)).mul ((hE c).mul hS) j).trans_eq (by unfold taylorCost; ring)

theorem integral_divisor {ι κ Λ : Type*} {z : Λ → Fin 4 → ℤ}
    (F : ι → Poly ℤ) {T : κ → Poly ℤ} {g : ℤ}
    (hT : ∀ i d, g ∣ raw z T J i d)
    (l : Λ) (j : Jet J) (a b c : ι) (d : κ) :
    g ∣ integral z F T J l j a b c d := by
  have hS : TaylorDiv J g (shift (z l) (T d)) := fun j => hT (l,j) d
  unfold integral
  rw [map_mul, map_mul, map_mul]
  exact ((hS.mul_left _).mul_left _) j

namespace Grid

variable (g : Centers x y)

theorem raw_E_bound (i : Tag x y J) (a : BaseRow x y J) :
    (raw g.point (interpolation x y J) J i a).natAbs ≤ g.interpolationMax J := by
  rw [raw_interpolation]
  let f (m n : ℕ) := entryMax (g.columns J 1 (Row m n J))
  change _ ≤ f (Fintype.card (Fin x)) (Fintype.card (Fin y))
  rw [Fintype.card_fin, Fintype.card_fin]
  exact le_entryMax (g.columns J 1 (Row x y J)) i a

variable [Fintype (Probe M N e L u C D)]

theorem raw_F_bound (i : Tag x y J) (p : Probe M N e L u C D) :
    (raw g.point (primary M N e L u C D) J i p).natAbs ≤ g.firstMax M N e L u J C D := by
  rw [raw_primary]
  exact le_entryMax (fun z : Tag x y J => g.firstEntry M N e L u C D z) i p

theorem raw_difference_bound (i : Tag x y J) (p : Probe M N e L u C D) :
    (raw g.point (difference M N e L k u J C D) J i p).natAbs ≤ g.probeMax M N e L k u J C D := by
  rw [raw_difference]
  exact g.difference_le i p

theorem primary_bound (l : Label x y) (j : Jet J) (a b c : BaseRow x y J)
    (d : Probe M N e L u C D) :
    (integral g.point (interpolation x y J) (primary M N e L u C D) J l j a b c d).natAbs ≤
      taylorCost J * (g.interpolationMax J ^ 3 * g.firstMax M N e L u J C D) :=
  integral_height (g.raw_E_bound) (g.raw_F_bound) l j a b c d

theorem rectangle_bound (l : Label x y) (j : Jet J) (a b c : BaseRow x y J)
    (d : Probe M N e L u C D) :
    (integral g.point (interpolation x y J) (difference M N e L k u J C D) J l j a b c d).natAbs ≤
      taylorCost J * g.ordinaryMax M N e L k u J C D :=
  integral_height (g.raw_E_bound) (g.raw_difference_bound) l j a b c d

end Grid

theorem OrdinaryTarget.secondary_dvd {g : Centers x y}
    (h : OrdinaryTarget g M N e L k u J C D a t)
    (l : Label x y) (j : Jet J) (r s v : BaseRow x y J) (p : Probe M N e L u C D) :
    (guaranteed t L k u J D : ℤ) ∣
      integral g.point (interpolation x y J) (secondary M N e L k u J C D) J l j r s v p := by
  apply integral_divisor
  intro i d
  rw [raw_secondary, guaranteed, Nat.cast_pow]
  exact h.size.divisor i d

theorem integral_sub {ι κ Λ : Type*} (z : Λ → Fin 4 → ℤ) (F : ι → Poly ℤ)
    (T U : κ → Poly ℤ) (l : Λ) (j : Jet J) (r s v : ι) (p : κ) :
    integral z F (T-U) J l j r s v p =
      integral z F T J l j r s v p - integral z F U J l j r s v p := by
  simp only [integral, Pi.sub_apply, mul_sub, map_sub, coeff_sub]

theorem OrdinaryTarget.rectangle_modEq {g : Centers x y}
    (h : OrdinaryTarget g M N e L k u J C D a t)
    (l : Label x y) (j : Jet J) (r s v : BaseRow x y J) (p : Probe M N e L u C D) :
    integral g.point (interpolation x y J) (difference M N e L k u J C D) J l j r s v p ≡
      integral g.point (interpolation x y J) (primary M N e L u C D) J l j r s v p
        [ZMOD (guaranteed t L k u J D : ℤ)] := by
  rw [difference, integral_sub, Int.modEq_iff_dvd, sub_sub_cancel]
  exact h.secondary_dvd l j r s v p

theorem OrdinaryHelper.rectangle_modEq {g f : Centers x y} {v q : ℕ}
    (h : OrdinaryHelper g f M N e L k u J C D v t q)
    (l : Label x y) (j : Jet J) (r s w : BaseRow x y J) (p : Probe M N e L u C D) :
    integral f.point (interpolation x y J) (difference M N e L k u J C D) J l j r s w p ≡
      integral g.point (interpolation x y J) (difference M N e L k u J C D) J l j r s w p
        [ZMOD (q : ℤ)] := by
  let F := interpolation x y J
  let T := difference M N e L k u J C D
  have he := Grid.columns_modEq h.congruent ((F r * F s) * (F w * T p))
    (rows := fun _ => True) (l,j) ⟨0,trivial⟩
  simpa only [Grid.columns, monomial_zero', map_one, mul_one, integral, F, T] using he

end Singmaster.Products
