module
public import Resonant.ShapePair.Center

@[expose] public noncomputable section
namespace Corner.ShapePair
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}

def width (A h : ℝ) := (A+1)*h^2

structure Space (ρ h γ A : ℝ) (n : ℕ) : Prop where
  large : 4*(A+1) < ρ^2*n
  small : 2*width A h < γ/8

lemma space (B : Block v P) (A : ℝ) (hg : 0 < γ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ B.K, ∀ n, High h n → Space ρ h γ A n := by
  obtain ⟨D,hD,hb⟩ := SmallBand.uniform_inverse B
  have hu := tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1/3:ℝ) < 0)
  have ht : Tendsto (fun h : ℝ => 2*width A h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [width] using (((Azimuth.small.pow 2).const_mul (A+1)).const_mul 2)
  filter_upwards [hu.eventually (eventually_gt_atTop (D^2*|4*(A+1)|)),
    ht.eventually (gt_mem_nhds (by positivity : 0 < γ/8))] with h hn hs ρ hr n he
  have hp : 0 < ρ := (B.smooth (B.inside hr)).1
  refine ⟨?_,hs⟩
  rw [← div_lt_iff₀' (sq_pos_of_pos hp),div_eq_inv_mul,← inv_pow]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hb ρ hr) 2) (abs_nonneg _)))
    (lt_of_lt_of_le hn he)

lemma spacing (hk : k < n) (hp : 0 < ρ) :
    ρ^2*n*h^2 ≤ cell v (B.Y ρ) h n m - cell v (B.Y ρ) h k m := by
  have hi := SmallBand.spacing hk hp
  rw [← sub_div,le_div_iff₀ hp] at hi
  change _ ≤ (-v.a + (h*ρ*n)^2 + (h*m)^2) - (-v.a + (h*ρ*k)^2 + (h*m)^2)
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg h)]

structure Rim (L : Levels) (h : ℝ) (n m : ℕ) (a r : ℝ) : Prop where
  prev : L h (n-1) m true < a-r
  next : a+r < L h (n+1) m false
  both : ∀ s, |L h n m s - a| < r

structure Margin (L : Levels) (h : ℝ) (n m : ℕ) (a r : ℝ) : Prop where
  pos : n ≠ 0
  prev : L h (n-1) m true < a-2*r
  next : a+2*r < L h (n+1) m false
  both : ∀ s, |L h n m s - a| ≤ r-h^2

lemma margin (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hs : Space ρ h γ (coefficient S γ C) n)
    (hb : cell v (B.Y ρ) h n m ≤ γ/4) :
    Margin (B.levels ρ) h n m (cell v (B.Y ρ) h n m) (width (coefficient S γ C) h) := by
  have ha := H.coefficient_pos
  have hh := H.valid.hp
  have hp : 0 < ρ := H.valid.rho
  have hn : n ≠ 0 := by
    intro hn
    have ht := hs.large
    rw [hn,Nat.cast_zero,mul_zero] at ht
    linarith
  have h₀ : cell v (B.Y ρ) h n m ≤ γ/2 := hb.trans (by linarith [H.ground.pos])
  have hl := spacing (B := B) (h := h) (m := m) (show n-1 < n by omega) hp
  have hr := spacing (B := B) (h := h) (m := m) (Nat.lt_succ_self n) hp
  have ht := mul_lt_mul_of_pos_right hs.large (sq_pos_of_pos hh)
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n)) (sq_nonneg ρ))
    (sq_nonneg h)
  have hl' : cell v (B.Y ρ) h (n-1) m ≤ γ/2 :=
    le_trans (sub_nonneg.mp (le_trans (by positivity) hl)) h₀
  refine ⟨hn,?_,?_,fun s => ?_⟩
  · unfold width
    linarith only [hl,ht,(abs_le.mp (cell_bound H hl' true)).2,
      mul_pos ha (sq_pos_of_pos hh),sq_pos_of_pos hh]
  · rcases le_total (cell v (B.Y ρ) h (n+1) m) (γ/2) with he|he
    · unfold width
      linarith only [hr,ht,hu,(abs_le.mp (cell_bound H he false)).1,
        mul_pos ha (sq_pos_of_pos hh),sq_pos_of_pos hh]
    linarith only [hb,hs.small,cell_large H he false]
  unfold width
  linarith only [cell_bound H h₀ s]

end Corner.ShapePair
