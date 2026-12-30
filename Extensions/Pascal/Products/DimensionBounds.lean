module

public import Pascal.Products.Degrees

/-!
# Common matrix dimension constant

Both the fourfold interpolation space and the probe row count are bounded
by the same explicit multiple of the Taylor column count.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {x y M N e J W L k u C D R K : ℕ}

def pack (a : Fin x) (j : Fin (J+1)) : ℕ := (finProdFinEquiv (a,j)).val

theorem pack_lt (a : Fin x) (j : Fin (J+1)) : pack a j < x*(J+1) :=
  (finProdFinEquiv (a,j)).isLt

theorem pack_eq {a b : Fin x} {i j : Fin (J+1)} (h : pack a i = pack b j) :
    a = b ∧ i = j := by
  have he : (a,i) = (b,j) := finProdFinEquiv.injective (Fin.ext h)
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

def jetAt (r : Jet J) (j : Fin 4) : Fin (J+1) :=
  ⟨r.1 j, Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans r.2)⟩

/-- Encode both labels in the first two monomial exponents. -/
noncomputable def packRow (i : (Fin x × Fin y) × Jet J) : Subtype (Row x y J) :=
  ⟨Finsupp.equivFunOnFinite.symm
    ![pack i.1.1 (jetAt i.2 0), pack i.1.2 (jetAt i.2 1), i.2.1 2, i.2.1 3], by
      have h := i.2.2
      rw [degree_four] at h
      exact ⟨pack_lt _ _, pack_lt _ _, show i.2.1 2 + i.2.1 3 ≤ J by omega⟩⟩

theorem packRow_injective : Function.Injective (packRow (x := x) (y := y) (J := J)) := by
  intro i j h
  have hh (a : Fin 4) : (packRow i).1 a = (packRow j).1 a :=
    congrArg (fun s : Subtype (Row x y J) => s.1 a) h
  obtain ⟨ha, h₀⟩ := pack_eq (a := i.1.1) (b := j.1.1)
    (i := jetAt i.2 0) (j := jetAt j.2 0) (hh 0)
  obtain ⟨hb, h₁⟩ := pack_eq (a := i.1.2) (b := j.1.2)
    (i := jetAt i.2 1) (j := jetAt j.2 1) (hh 1)
  refine Prod.ext (Prod.ext ha hb) (Subtype.ext ?_)
  ext a
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl
  · exact congrArg Fin.val h₀
  · exact congrArg Fin.val h₁
  · exact hh 2
  · exact hh 3

theorem row_card_lower (x y J : ℕ) :
    Nat.card ((Fin x × Fin y) × Jet J) ≤ Nat.card (Subtype (Row x y J)) :=
  Nat.card_le_card_of_injective _ packRow_injective

theorem probe_card_lower (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (hx : x ≤ M) (hy : y ≤ N) (budget : Budget L k u J C D) :
    Nat.card ((Fin x × Fin y) × Jet J) ≤ Nat.card (Probe M N e L u C D) := by
  have : Finite (Probe M N e L u C D) := probe_finite hM hN he
  let f : Subtype (Row x y J) → Probe M N e L u C D := fun s =>
    Sum.inl ⟨s.1, (s.2.weight (weights4_fits hx hy he)).mono (selector_le_firstCut budget _)⟩
  refine (row_card_lower x y J).trans (Nat.card_le_card_of_injective f ?_)
  intro i j heq
  exact Subtype.ext (congrArg (fun z : Subtype (firstRows M N e L u D) => z.val)
    (Sum.inl.inj heq))

theorem degree_product (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (W : ℕ) :
    (∏ j, (1 + 4 * (sides M N e j * W))) ≤ 256 * (M*N*e^2*(W+1)^4) := by
  have h (j : Fin 4) :
      1 + 4 * (sides M N e j * W) ≤ 4 * sides M N e j * (W+1) := by
    linarith only [sides_pos hM hN he j]
  apply (Finset.prod_le_prod (s := Finset.univ) (fun j _ => h j)).trans
  rw [Fin.prod_univ_four]
  change 4*M*(W+1)*(4*N*(W+1))*(4*e*(W+1))*(4*e*(W+1)) ≤ _
  exact le_of_eq (by ring)

def matrixConstant (R e K : ℕ) : ℕ := 65536 * R^2 * e^2 * K^4

theorem matrixConstant_pos (hR : 0 < R) (he : 0 < e) (hK : 0 < K) :
    0 < matrixConstant R e K :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hR)) (Nat.pow_pos he))
    (Nat.pow_pos hK)

theorem degree_product_ratio (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (hx : M ≤ R*x) (hy : N ≤ R*y) (hK : W+1 ≤ K*(J+1)) :
    (∏ j, (1 + 4 * (sides M N e j * W))) ≤
      matrixConstant R e K * Nat.card ((Fin x × Fin y) × Jet J) := by
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.pow_le_pow_left hK 4
  rw [Nat.mul_pow] at h₂
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (jet_card_ratio J))
  apply (degree_product hM hN he W).trans
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  apply (Nat.mul_le_mul_left 256 (Nat.mul_le_mul (Nat.mul_le_mul_right (e^2) h₁) h₃)).trans
  unfold matrixConstant
  exact le_of_eq (by ring)

theorem common_dimension_bound
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (budget : Budget L k u J C D)
    (hx : x ≤ M) (hy : y ≤ N) (hx' : M ≤ R*x) (hy' : N ≤ R*y)
    (hK : (D+C+2)*(L*u)+1 ≤ K*(J+1)) :
    let d := Nat.card ((Fin x × Fin y) × Jet J)
    let r := Nat.card (Probe M N e L u C D)
    d ≤ r ∧ r ≤ matrixConstant R e K * d ∧
      (∏ j, (1 + 4 * (sides M N e j * ((D+C+2)*(L*u))))) ≤ matrixConstant R e K * d := by
  refine ⟨probe_card_lower hM hN he hx hy budget, ?_, degree_product_ratio hM hN he hx' hy' hK⟩
  apply (probe_card_ratio hM hN he hx' hy' hK).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 512 ≤ 65536))))

end Singmaster.Products
