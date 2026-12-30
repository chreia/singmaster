module

public import Pascal.Contact.Order

/-!
# A linear auxiliary polynomial in the upper slots

After each translation retain the base triangle below L. The determinant
times an ordinary base polynomial of degrees in [L-2p, L-p) lies in this
triangle and supplies a free strip of coefficients.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Contact.Plain

open MvPolynomial Fintype Slot Direct

/-- Local order at one translated mark. -/
def L (p : ℕ) := 3*p+172*p/1000
/-- Strict cutoff for the total base degree after grouping powers into row blocks. -/
def H (p : ℕ) := (29917*p)/10000

abbrev Domain (p h₁ h₂ : ℕ) := (Tri (H p) × Tri 2) × Marks h₁ h₂
abbrev Box (p : ℕ) := Tri (L p) × Tri 2
/-- An ordinary monomial in the strip of base degrees from L-2p through L-p-1. -/
abbrev Free (p : ℕ) := Σ t : Fin p, Fin (p+172*p/1000+(t.val+1))

theorem free_count (p : ℕ) : 2 * card (Free p) = p * (3*p+2*(172*p/1000)+1) := by
  simp only [Free, card_sigma, card_fin, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i => i), mul_one]
  rw [Nat.mul_add 2, Nat.mul_add 2 (∑ i ∈ Finset.range p, i), mul_comm 2 (∑ i ∈ Finset.range p, i),
    Finset.sum_range_id_mul_two]
  cases p with
  | zero => simp
  | succ p => rw [Nat.succ_sub_one]; ring

variable {p h₁ h₂ m n : ℕ} {K : Type*} [CommRing K]

/-- The number of free coefficients exceeds the local conditions at all marks.
Twice the surplus per mark is at least 615645 p² / 10⁸. -/
theorem slots (hp : 10000 ≤ p) (hh : 0 < h₁) (hk : 0 < h₂) :
    card (Marks h₁ h₂) * card (Box p) <
      card (Domain p h₁ h₂) + card (Marks h₁ h₂) * card (Free p) := by
  rw [show card (Domain p h₁ h₂) =
    card (Tri (H p) × Tri 2) * card (Marks h₁ h₂) from card_prod _ _,
    Nat.mul_comm _ (card (Marks h₁ h₂)),
    ← Nat.mul_add]
  apply Nat.mul_lt_mul_of_pos_left _ (by simpa [Marks] using Nat.mul_pos hh hk)
  have he : card (Tri 2) = 3 := by have := twice_card_tri 2; omega
  rw [show card (Box p) = card (Tri (L p)) * card (Tri 2) from card_prod _ _, card_prod, he]
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  rw [Nat.mul_add 2, ← Nat.mul_assoc 2 (card (Tri (H p))),
      ← Nat.mul_assoc 2 (card (Tri (L p))), twice_card_tri, twice_card_tri, free_count]
  apply Nat.lt_of_mul_lt_mul_left (a := 10000*10000)
  rw [Nat.mul_add (10000*10000)]
  have aux (x y : ℕ) : (10000*10000)*((x+1)*x*y) = (10000*(x+1))*(10000*x)*y := by ring
  rw [aux, aux, mul_mul_mul_comm 10000 10000 p]
  unfold L H
  refine lt_of_le_of_lt (b := (31721*p)*(31721*p)*3)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))) ?_
  refine lt_of_lt_of_le (b := (29916*p)*(29916*p)*3+(10000*p)*(33438*p)) ?_
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.mul_le_mul_left _ (by omega)))
  exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right (show 0 < 615645*p^2 by positivity)) (by ring)

def e (i : Free p) : Exponent :=
  exponent i.2.val (p+172*p/1000+i.1.val-i.2.val) 0 0

theorem e_inj : Function.Injective (e (p := p)) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
  have hx : j = b := congrArg (fun t => t x) h
  have hy : p+172*p/1000+i-j = p+172*p/1000+a-b := congrArg (fun t => t y) h
  change j < p+172*p/1000+(i+1) at hj
  change b < p+172*p/1000+(a+1) at hb
  obtain rfl : j = b := hx
  obtain rfl : i = a := by omega
  rfl

theorem strip (v : Free p → K) {i : Exponent} (h : i ∈ (encode e v).support) :
    p+172*p/1000 ≤ i x+i y ∧ i x+i y < 2*p+172*p/1000 ∧ i z+i w = 0 := by
  obtain ⟨j, rfl⟩ := encode_support (e := e) (a := v) h
  simp only [e, exponent_x, exponent_y, exponent_z, exponent_w]
  have h₁ := j.1.isLt
  have h₂ : j.2.val < p+172*p/1000+(j.1.val+1) := j.2.isLt
  rw [Nat.add_sub_of_le (show j.2.val ≤ p+172*p/1000+j.1.val by omega)]
  exact ⟨Nat.le_add_right _ _, by omega, trivial⟩

theorem det_shape {i : Exponent} (hi : i ∈ (detPoly p : Poly K).support) :
    i x+i y = p ∧ i z+i w = 1 := by
  have hterm (u v : Slot) (h : i ∈ ((X u : Poly K)^p * X v).support) :
      i = Finsupp.single u p + Finsupp.single v 1 := by
    rw [X_pow_eq_monomial, show (X v : Poly K) = monomial (Finsupp.single v 1) 1 by rfl,
      monomial_mul_monomial] at h
    exact Finset.mem_singleton.mp (support_monomial_subset h)
  rcases Finset.mem_union.mp (support_sub Slot _ _ hi) with h | h
  · simp [hterm x w h]
  · simp [hterm y z h]

def term (i : Box p) := exponent (first i.1) (second i.1) (first i.2) (second i.2)
def cut (p : ℕ) : Poly K →+ (Box p → K) :=
  AddMonoidHom.mk' (fun f i => f.coeff (term i)) (by intro a b; funext i; simp)

theorem term_surj {e : Exponent} (h : e x+e y < L p ∧ e z+e w < 2) :
    ∃ i : Box p, term i = e := by
  refine ⟨(⟨⟨e x+e y+1, by omega⟩, ⟨e x, by simp⟩⟩,
    ⟨⟨e z+e w+1, by omega⟩, ⟨e z, by simp⟩⟩), ?_⟩
  change exponent (e x) (e x + e y + 1 - (e x + 1))
    (e z) (e z + e w + 1 - (e z + 1)) = _
  rw [show e x + e y + 1 - (e x + 1) = e y by omega,
    show e z + e w + 1 - (e z + 1) = e w by omega, exponent_recover]

def assemble (p : ℕ) : (Free p → K) →+ Poly K :=
  AddMonoidHom.mk' (fun v => detPoly p * encode e v)
    (by intro u v; rw [map_add, mul_add])

theorem assemble_inj [IsDomain K] : Function.Injective (assemble (K := K) p) := by
  intro u v h
  exact encode_inj e_inj (mul_left_cancel₀ (det_ne_zero p) h)

theorem in_box (u : Free p → K) : ∀ i ∈ (assemble p u).support, i x+i y < L p ∧ i z+i w < 2 := by
  intro i hi
  change i ∈ (detPoly p * encode e u).support at hi
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hi)
  have := det_shape hj
  have := strip u hk
  simp only [L, Finsupp.add_apply]
  omega

def saved (p : ℕ) : (Free p → K) →+ (Box p → K) :=
  (cut p).comp (assemble p)

theorem saved_inj [IsDomain K] : Function.Injective (saved (K := K) p) := by
  intro u v h
  apply assemble_inj
  apply MvPolynomial.ext
  intro i
  by_cases hi : i x+i y < L p ∧ i z+i w < 2
  · obtain ⟨j, rfl⟩ := term_surj hi
    exact congrFun h j
  rw [notMem_support_iff.mp (mt (in_box u i) hi), notMem_support_iff.mp (mt (in_box v i) hi)]

/-- The determinant contributes 2p and the strip contributes at least L-2p. -/
theorem saved_order [Fact p.Prime] [CharP K p] (t : Free p → K) :
    Deep p (L p) (assemble p t) := by
  rw [show L p = 2*p+(p+172*p/1000) by unfold L; omega]
  exact (Deep.det (K := K) p).times (Deep.high p (f := encode e t) (fun _ hi => (strip t hi).1))

end Singmaster.Contact.Plain
end
