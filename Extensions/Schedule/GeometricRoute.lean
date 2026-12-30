module

public import Schedule.AssembleBound

/-!
# Cost of a closed tour through the nine comparison sites

The route travels to the right along the horizontal axis, then back along
the top edge. Two applications of the triangle inequality suffice.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numerals

open Finset

variable {E : Type} [MetricSpace E]

def tour (pt : ℝ → ℝ → E) (G τ : ℝ) : ℕ → E
  | 0 => pt (-1) 0
  | 1 => pt 0 0
  | 2 => pt 2 0
  | 3 => pt (1+G) 0
  | 4 => pt (2+2*G) 0
  | 5 => pt (1+G) τ
  | 6 => pt 1 τ
  | 7 => pt 0 τ
  | _ => pt 0 (2*τ)

theorem tour_bound (pt : ℝ → ℝ → E)
    (flat : ∀ x u y : ℝ, x ≤ y → dist (pt x u) (pt y u) = y-x)
    (rise : ∀ x u v : ℝ, u ≤ v → dist (pt x u) (pt x v) = v-u)
    {G τ : ℝ} (hG : 1 ≤ G) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    let f := tour pt G τ
    (∑ i ∈ range 8, dist (f i) (f (i+1))) + dist (f 8) (f 0) ≤ 2*(5+2*G) := by
  intro f
  have hvr := dist_triangle (pt (2+2*G) 0) (pt (1+G) 0) (pt (1+G) τ)
  rw [dist_comm (pt (2+2*G) 0) (pt (1+G) 0), flat _ _ _ (by linarith),
    rise _ _ _ ht] at hvr
  have hwa := dist_triangle (pt 0 (2*τ)) (pt 0 0) (pt (-1) 0)
  rw [dist_comm (pt 0 (2*τ)) (pt 0 0), rise _ _ _ (by linarith),
    dist_comm (pt 0 0) (pt (-1) 0), flat _ _ _ (by norm_num)] at hwa
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change dist (pt (-1) 0) (pt 0 0) + dist (pt 0 0) (pt 2 0) +
    dist (pt 2 0) (pt (1+G) 0) + dist (pt (1+G) 0) (pt (2+2*G) 0) +
    dist (pt (2+2*G) 0) (pt (1+G) τ) + dist (pt (1+G) τ) (pt 1 τ) +
    dist (pt 1 τ) (pt 0 τ) + dist (pt 0 τ) (pt 0 (2*τ)) +
    dist (pt 0 (2*τ)) (pt (-1) 0) ≤ _
  rw [flat _ _ _ (by norm_num), flat _ _ _ (by norm_num),
    flat _ _ _ (by linarith), flat _ _ _ (by linarith),
    dist_comm (pt (1+G) τ) (pt 1 τ), flat _ _ _ (by linarith),
    dist_comm (pt 1 τ) (pt 0 τ), flat _ _ _ (by norm_num), rise _ _ _ (by linarith)]
  linarith only [hvr, hwa, ht']


end Singmaster.Numerals
