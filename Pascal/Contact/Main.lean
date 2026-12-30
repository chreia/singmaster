module

public import Pascal.Contact.Linear

/-!
# Simultaneous contact at the entire rectangular array

The coefficient count uses independent residue classes in each row.
Linearity in the upper slots is preserved under Witt translation.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Contact.Plain

open MvPolynomial Fintype Slot Elimination Direct

variable {p h₁ h₂ m n : ℕ} {K : Type*} [CommRing K]

/-- Choose independent residues for both base exponents and at most one upper factor. -/
def source (t : Domain p h₁ h₂) : Exponent :=
  exponent (h₁ * first t.1.1 + t.2.1.val) (h₂ * second t.1.1 + t.2.2.val)
    (first t.1.2) (second t.1.2)

private theorem unpack {h a b : ℕ} {r s : Fin h}
    (e : h*a+r.val = h*b+s.val) : a = b ∧ r = s := by
  have hpos := Nat.zero_lt_of_lt r.isLt
  have hu := congrArg (fun n => n / h) e
  simp only [Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, Nat.div_eq_of_lt s.isLt,
    Nat.add_zero] at hu
  subst b
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel e)⟩

theorem source_inj : Function.Injective (source (p := p) (h₁ := h₁) (h₂ := h₂)) := by
  intro t u h
  have hx : h₁*first t.1.1 + t.2.1.val = h₁*first u.1.1 + u.2.1.val := congrArg (fun i => i x) h
  have hy : h₂*second t.1.1 + t.2.2.val = h₂*second u.1.1 + u.2.2.val := congrArg (fun i => i y) h
  obtain ⟨ha, hr⟩ := unpack hx
  obtain ⟨hb, hs⟩ := unpack hy
  exact Prod.ext (Prod.ext (tri_ext ha hb) (tri_ext
    (congrArg (fun i => i z) h) (congrArg (fun i => i w) h))) (Prod.ext hr hs)

private theorem row {h : ℕ} (a p : ℕ) (s : Fin h) (u : ℕ) (hu : u ≤ 1)
    (hm : 1000 ≤ m) (hh : 500*h ≤ 501*m) :
    1000*(h*a+s.val+p*u) ≤ (1002*(a+1)+1*p)*m := by
  have h₁ : 1000*h ≤ 1002*m := by omega
  have h₂ := Nat.mul_le_mul_left p (show u ≤ 1 by omega)
  calc
    _ ≤ 1000*(h*a+h+p*1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left s.isLt.le _) h₂)
    _ = (1000*h)*(a+1) + 1*p*1000 := by ring
    _ ≤ (1002*m)*(a+1) + 1*p*m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_left _ hm)
    _ = _ := by ring

theorem bounds (hp : 10000 ≤ p) (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    (hh₁ : 500*h₁ ≤ 501*m) (hh₂ : 500*h₂ ≤ 501*n)
    (u : Domain p h₁ h₂ → K) :
    Control p m n 1 3 (encode source u) := by
  have hx (i : Exponent) (hi : i ∈ (encode source u).support) :
      i z ≤ 1 ∧ i w ≤ 1 ∧ (i x+p*i z)*n+(i y+p*i w)*m ≤ 3*p*m*n := by
    obtain ⟨j, rfl⟩ := encode_support (e := source) (a := u) hi
    simp only [source, exponent_x, exponent_y, exponent_z, exponent_w]
    have := triangular j.1.2
    refine ⟨by omega, by omega, ?_⟩
    have h₁ := Nat.mul_le_mul_right n (row (first j.1.1) p j.2.1 (first j.1.2) (by omega) hm hh₁)
    have h₂ := Nat.mul_le_mul_right m (row (second j.1.1) p j.2.2 (second j.1.2) (by omega) hn hh₂)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000 by decide)
    rw [Nat.mul_add 1000, ← Nat.mul_assoc 1000, ← Nat.mul_assoc 1000]
    refine (Nat.add_le_add h₁ h₂).trans ?_
    have ht := triangular j.1.1
    have hh : 10000 * H p ≤ 29917*p := by unfold H; omega
    rw [mul_right_comm _ n m, ← Nat.add_mul, ← Nat.add_mul,
      ← Nat.mul_assoc 1000, ← Nat.mul_assoc 1000, ← Nat.mul_assoc 1000]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨?_, ?_, ?_⟩ <;> intro i hi
  · simpa [point, cost] using (hx i hi).1
  · simpa [point, cost] using (hx i hi).2.1
  · have h := (hx i hi).2.2
    exact le_trans (le_of_eq (by simp only [point, cost]; ring)) h

def low (p : ℕ) (marks : Marks h₁ h₂ → Point K) :
    (Domain p h₁ h₂ → K) →+ (Marks h₁ h₂ → Box p → K) :=
  AddMonoidHom.mk' (fun u a => cut p (translate p (marks a) (encode source u)))
    (by intro u v; funext a; simp only [map_add, Pi.add_apply])

/-- A single nonzero polynomial of joint row weight at most 3p, linear in the
upper coordinates, realizes the required order at every mark. -/
theorem contact [Fact p.Prime] (hp : 10000 ≤ p)
    (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    (h₁p : 0 < h₁) (h₂p : 0 < h₂) (hh₁ : 500*h₁ ≤ 501*m) (hh₂ : 500*h₂ ≤ 501*n)
    (marks : Marks h₁ h₂ → Point (ZMod p)) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Control p m n 1 3 f ∧ Cap (point 0 0 1 1) 1 f ∧
      ∀ i, Deep p (L p) (translate p (marks i) f) := by
  obtain ⟨u, hu, h⟩ := auxiliary (slots hp h₁p h₂p)
    (low p marks) (saved p) saved_inj
  have hb := bounds hp hm hn hh₁ hh₂ u
  have ht : Cap (point 0 0 1 1) 1 (encode source u) := by
    intro i hi
    obtain ⟨j, rfl⟩ := encode_support (e := source) (a := u) hi
    simpa [cost, point, source, Nat.lt_succ_iff] using triangular j.1.2
  refine ⟨encode source u, fun he => hu <| encode_inj source_inj
    (he.trans (map_zero _).symm), hb, ht, ?_⟩
  intro a
  obtain ⟨u₀, hw⟩ := h a
  let f := translate p (marks a) (encode source u)
  have high : ∀ i ∈ (f-assemble p u₀).support, L p ≤ i x+i y := by
    intro i hi
    by_contra! hlt
    have hus : i z+i w < 2 := by
      rcases Finset.mem_union.mp (support_sub Slot _ _ hi) with h'|h'
      · have hz : Cap (point 0 0 1 1) 1 f :=
          ht.translated p (marks a) (by simp [point]) (by simp [point])
        simpa [cost, point, Nat.lt_succ_iff] using hz _ h'
      · exact (in_box u₀ i h').2
    obtain ⟨j, rfl⟩ := term_surj (p := p) (e := i) ⟨hlt, hus⟩
    exact mem_support_iff.mp hi (by simp only [coeff_sub, sub_eq_zero]; exact congrFun hw j)
  simpa using (Deep.high p high).plus (saved_order u₀)

end Singmaster.Contact.Plain
end
