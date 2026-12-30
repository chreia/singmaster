module

public import Wide.FixedWide.Powers

/-!
# Integer bounds for each signed combination
-/

@[expose] public section

namespace Singmaster.FixedWide

open Products Polarization

variable {t n m N k a b q r s v e x M : ℕ}

theorem signed_power {σ : Type} {A : σ → Inputs a → ℤ}
    (h : Signs A) (b : σ) (z : Inputs a → ℤ) {H S : ℕ}
    (hc : (Fintype.card (Inputs a))^(S*(S+1)) ≤ H) (hz : ∀ i, ((z i).natAbs+1)^(S+1) ≤ H) :
    ((∑ i, A b i * z i).natAbs+1)^S ≤ H := by
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => (z i).natAbs) Finset.univ_nonempty
  have hle := h.natAbs_sum b z (fun i => hmax i (Finset.mem_univ _))
  have hp : (∑ i, A b i * z i).natAbs+1 ≤ Fintype.card (Inputs a) * ((z j).natAbs+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add hle Fintype.card_pos
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero S)).mp
  rw [← Nat.pow_mul]
  apply (Nat.pow_le_pow_left hp _).trans
  rw [Nat.mul_pow, pow_succ' H]
  have hp' := Nat.pow_le_pow_left (hz j) S
  rw [← Nat.pow_mul, Nat.mul_comm (S+1) S] at hp'
  exact Nat.mul_le_mul hc hp'


def heightFloor (a s : ℕ) := (Fintype.card (Inputs a))^(s*(s+1))

variable {σ : Type} {A : σ → Inputs a → ℤ}

def Family.encode (F : Family x t M k a) (A : σ → Inputs a → ℤ)
    (i : Fin x × Fin 1) (j : σ) : ℤ := ∑ u, A j u * F.input i u

theorem target_cost (h : Left t n m) (H : Left t N k) (w : Window n m b r)
    (ha : 0 < a) (hs : 3 ≤ s) (hr : 2*s+1 ≤ r) (hk : s < k*a)
    (hfar : (4*m)^(2*r) ≤ n) (ht : targetFloor k a s e ≤ t)
    (hA : Signs A) (hc : heightFloor a s ≤ t) (i : Fin (b+1) × Fin 1) (j : σ) :
    (((target a h H w.le).encode A i j).natAbs+1)^s ≤ t :=
  signed_power hA j _ hc (input_target h H w ha hs hr hk hfar ht i)

theorem Family.helper_cost (F : Family x t M k a)
    (hM : 0 < M) (hk : 0 < k) (ha : 0 < a) (he : 0 < e)
    (hq : 0 < q) (hcop : q.Coprime t) (hR : a+4 ≤ M)
    (hA : Signs A) (hc : heightFloor a v ≤ t)
    (hf : helperBase (max M (k*a)) q e ^ (v+1) ≤ t)
    (i : Fin x × Fin 1) (j : σ) :
    (((F.lift hM hk hq hcop).encode A i j).natAbs+1)^v ≤ t :=
  signed_power hA j _ hc (fun l => (Nat.pow_le_pow_left
    (F.input_helper hM hk ha he hq hcop hR i l) _).trans hf)

end Singmaster.FixedWide
